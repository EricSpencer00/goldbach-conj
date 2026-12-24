/*
 * goldbach.c -- segmented, bit-parallel verifier for the even Goldbach
 * conjecture on a range of even numbers, plus an independent Miller-Rabin
 * cross-checker.
 *
 * For every even n in [lo, hi] it finds the MINIMAL prime p such that n - p
 * is also prime, and reports aggregate evidence:
 *   - count of evens checked
 *   - sum of minimal p            (checksum; both modes must agree)
 *   - histogram of minimal p      (both modes must agree)
 *   - records of minimal p        (must match published tables)
 *   - number of primes in (lo, hi] (sieve mode; compare with known pi(x))
 * If some n has no partition with p below the search limit, that is
 * reported loudly (it would be a counterexample candidate) and the exit
 * status is 2.
 *
 * Indexing.  Even n = 2k.  Odd m = 2j + 1.  For odd p, n - p = 2(k - (p+1)/2) + 1,
 * so "n - p is prime" for all k of a segment is the odd-prime bitmap shifted
 * by s = (p+1)/2.  We OR these shifted bitmaps 64 evens at a time, in
 * increasing p, keeping only words that still have an uncovered even.  The
 * first p that covers an even is its minimal p.
 *
 * Modes:
 *   goldbach sieve LO HI [threads]   segmented sieve (fast path)
 *   goldbach mr    LO HI [threads]   per-n Miller-Rabin (independent check)
 * LO, HI: even, 4 <= LO <= HI < 2^63.  Scientific forms like 1e12 accepted.
 *
 * Output: one JSON object on stdout.
 */
#define _GNU_SOURCE
#include <inttypes.h>
#include <math.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef uint64_t u64;
typedef int64_t i64;
typedef unsigned __int128 u128;

/* ---------------------------------------------------------------------- */
/* parameters                                                              */

#ifndef SEG_LOG2
#define SEG_LOG2 23 /* evens per segment = 2^23 (n span 2^24) */
#endif
#define SEG_EVENS ((u64)1 << SEG_LOG2)
#define SEG_WORDS (SEG_EVENS / 64)

/* Partition primes p are searched up to PMAX inside the sieve. The largest
 * minimal p known below 4e18 is 9781, so 2^16 is a wide margin; beyond it
 * the code falls back to Miller-Rabin and says so. */
#define PMAX 65536u
#define HALO_BITS ((PMAX / 2 + 63) / 64 * 64) /* >= (p+1)/2 for p <= PMAX */
#define HALO_WORDS (HALO_BITS / 64)

/* Records: the run's first segment is processed alone with every n tracked;
 * its maximum minimal p becomes the floor for all other segments, which then
 * only track n whose minimal p reaches the floor.  Any later record or run
 * maximum must reach it, so nothing is lost. */

/* ---------------------------------------------------------------------- */
/* small primes                                                            */

static u64 *bp; /* base primes up to sqrt(hi), and at least up to PMAX */
static size_t nbp;
static u64 *pp;  /* odd partition primes 3..PMAX */
static size_t npp;

static void make_base_primes(u64 lim)
{
    if (lim < PMAX + 1) lim = PMAX + 1;
    unsigned char *c = calloc(lim + 1, 1);
    if (!c) { perror("calloc"); exit(1); }
    for (u64 i = 2; i * i <= lim; i++)
        if (!c[i])
            for (u64 j = i * i; j <= lim; j += i) c[j] = 1;
    size_t n = 0;
    for (u64 i = 2; i <= lim; i++) n += !c[i];
    bp = malloc(n * sizeof *bp);
    nbp = 0;
    for (u64 i = 2; i <= lim; i++)
        if (!c[i]) bp[nbp++] = i;
    free(c);
    pp = malloc(nbp * sizeof *pp);
    npp = 0;
    for (size_t i = 1; i < nbp && bp[i] <= PMAX; i++) pp[npp++] = bp[i];
}

static u64 isqrt64(u64 x)
{
    u64 r = (u64)sqrtl((long double)x);
    while (r * r > x) r--;
    while ((r + 1) * (r + 1) <= x) r++;
    return r;
}

/* ---------------------------------------------------------------------- */
/* deterministic Miller-Rabin for 64-bit integers                          */

static inline u64 mulmod(u64 a, u64 b, u64 m) { return (u64)((u128)a * b % m); }

static u64 powmod(u64 a, u64 e, u64 m)
{
    u64 r = 1;
    a %= m;
    while (e) {
        if (e & 1) r = mulmod(r, a, m);
        a = mulmod(a, a, m);
        e >>= 1;
    }
    return r;
}

static int is_prime_mr(u64 n)
{
    static const unsigned sp[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97};
    if (n < 2) return 0;
    for (size_t i = 0; i < sizeof sp / sizeof *sp; i++) {
        if (n == sp[i]) return 1;
        if (n % sp[i] == 0) return 0;
    }
    if (n < 97 * 97) return 1;
    u64 d = n - 1;
    int s = 0;
    while (!(d & 1)) d >>= 1, s++;
    /* Jim Sinclair's 7 bases: deterministic for all n < 2^64. */
    static const u64 bases[] = {2, 325, 9375, 28178, 450775, 9780504, 1795265022};
    for (size_t i = 0; i < 7; i++) {
        u64 a = bases[i] % n;
        if (a == 0) continue;
        u64 x = powmod(a, d, n);
        if (x == 1 || x == n - 1) continue;
        int comp = 1;
        for (int r = 1; r < s; r++) {
            x = mulmod(x, x, n);
            if (x == n - 1) { comp = 0; break; }
        }
        if (comp) return 0;
    }
    return 1;
}

/* ---------------------------------------------------------------------- */
/* result accumulation                                                     */

typedef struct { u64 n, p; } pair;

typedef struct {
    u64 evens;
    u64 sum_p;
    u64 primes; /* sieve mode: primes in (lo, hi] */
    u64 max_p, max_n;
    u64 fallback; /* n that needed p > PMAX */
    u64 fail;     /* n with no partition found at all (!) */
    u64 fail_n;
    u64 *hist;    /* indexed by prime index: 0 -> p=2, i -> pp[i-1] */
} stats;

typedef struct {
    pair *rec; /* local record chain, increasing n and p */
    size_t nrec;
    u64 rec_floor; /* records below this p are not tracked in this segment */
} segrec;

static size_t hist_len(void) { return npp + 2; } /* last bucket: p > PMAX */

static void stats_init(stats *s)
{
    memset(s, 0, sizeof *s);
    s->hist = calloc(hist_len(), sizeof(u64));
}

static void stats_add(stats *a, const stats *b)
{
    a->evens += b->evens;
    a->sum_p += b->sum_p;
    a->primes += b->primes;
    a->fallback += b->fallback;
    if (b->fail && (!a->fail || b->fail_n < a->fail_n)) a->fail_n = b->fail_n;
    a->fail += b->fail;
    if (b->max_p > a->max_p || (b->max_p == a->max_p && b->max_n < a->max_n)) {
        a->max_p = b->max_p;
        a->max_n = b->max_n;
    }
    for (size_t i = 0; i < hist_len(); i++) a->hist[i] += b->hist[i];
}

static size_t prime_index(u64 p) /* hist bucket */
{
    if (p == 2) return 0;
    if (p > PMAX) return npp + 1;
    size_t lo = 0, hi = npp;
    while (lo < hi) {
        size_t m = (lo + hi) / 2;
        if (pp[m] < p) lo = m + 1; else hi = m;
    }
    return lo + 1;
}

static void note(stats *s, u64 n, u64 p)
{
    s->evens++;
    s->sum_p += p;
    s->hist[prime_index(p)]++;
    if (p > s->max_p || (p == s->max_p && n < s->max_n)) { s->max_p = p; s->max_n = n; }
}

/* minimal p for n by Miller-Rabin, starting from odd partition prime index i0 */
static u64 minp_mr_from(u64 n, size_t i0)
{
    for (size_t i = i0; i < npp; i++) {
        u64 p = pp[i];
        if (p > n / 2) return 0;
        if (is_prime_mr(n - p)) return p;
    }
    u64 p = PMAX + 1;
    for (; p <= n / 2; p += 2)
        if (is_prime_mr(p) && is_prime_mr(n - p)) return p;
    return 0;
}

static u64 minp_mr(u64 n)
{
    if (n == 4) return 2;
    return minp_mr_from(n, 0);
}

/* ---------------------------------------------------------------------- */
/* sieve mode                                                              */

#ifdef PROFILE
#include <x86intrin.h>
static atomic_ullong prof_sieve, prof_cover, prof_dense, prof_sparse, prof_npass_d, prof_npass_s, prof_late;
#endif
static u64 g_lo, g_hi, g_klo, g_khi; /* k = n/2 */
static u64 g_seg0, g_nseg;
static atomic_ullong g_next;
static segrec *g_segrec;

/* Pre-sieve pattern for 3,5,7,11,13 over odd indices j: period 15015. */
#define PAT 15015u
static u64 pat[PAT + 1];

static void make_pattern(void)
{
    static const unsigned q[] = {3, 5, 7, 11, 13};
    for (u64 b = 0; b < 64 * (u64)PAT; b++) {
        u64 m = 2 * (b % PAT) + 1; /* residue class of 2j+1 mod 15015*2 */
        int comp = 0;
        for (int t = 0; t < 5; t++)
            if (m % q[t] == 0) comp = 1;
        if (!comp) pat[b / 64] |= (u64)1 << (b % 64);
    }
    pat[PAT] = pat[0];
}

typedef struct {
    u64 *sv;    /* sieve words: HALO_WORDS + SEG_WORDS (+1 pad) */
    u64 *cov;   /* covered words */
    uint32_t *act; /* active word list */
    pair *late;
    size_t nlate, caplate;
    stats st;
} worker;

static void late_push(worker *w, u64 n, u64 p)
{
    if (w->nlate == w->caplate) {
        w->caplate = w->caplate ? 2 * w->caplate : 4096;
        w->late = realloc(w->late, w->caplate * sizeof(pair));
    }
    w->late[w->nlate++] = (pair){n, p};
}

static int cmp_pair(const void *a, const void *b)
{
    const pair *x = a, *y = b;
    return (x->n > y->n) - (x->n < y->n);
}

/* Sieve odd numbers m = 2j+1 for j in [J0, J0 + nbits): bit b <-> j = J0 + b. */
static void sieve_odd(u64 *sv, i64 J0, u64 nwords)
{
    u64 nbits = nwords * 64;
    /* pattern for 3..13 */
    i64 r0 = J0 % (i64)PAT;
    if (r0 < 0) r0 += PAT;
    u64 off = (u64)r0; /* bit offset into pat */
    u64 qw = off / 64, sh = off % 64;
    for (u64 w = 0; w < nwords; w++) {
        u64 a = pat[qw], b = pat[qw + 1];
        sv[w] = sh ? (a >> sh) | (b << (64 - sh)) : a;
        if (++qw == PAT) qw = 0;
    }
    /* m <= 1 is not prime; restore 3,5,7,11,13 themselves */
    for (i64 j = J0; j < J0 + (i64)nbits && j <= 6; j++) {
        u64 b = (u64)(j - J0);
        u64 m = 2 * (u64)(j < 0 ? 0 : j) + 1;
        int prime = j > 0 && (m == 3 || m == 5 || m == 7 || m == 11 || m == 13);
        if (j <= 0 || prime) {
            if (prime) sv[b / 64] |= (u64)1 << (b % 64);
            else sv[b / 64] &= ~((u64)1 << (b % 64));
        }
    }
    i64 mlo = 2 * J0 + 1;
    i64 mhi = 2 * (J0 + (i64)nbits - 1) + 1;
    if (mhi < 3) return;
    u64 lim = isqrt64((u64)mhi);
    for (size_t i = 6; i < nbp && bp[i] <= lim; i++) { /* bp[6] = 17 */
        u64 q = bp[i];
        u64 start;
        u64 qq = q * q;
        if (mlo <= (i64)qq) start = qq;
        else {
            u64 ml = (u64)mlo;
            start = (ml + q - 1) / q * q;
            if (!(start & 1)) start += q;
        }
        u64 b = (start - 1) / 2 - (u64)J0; /* J0 may be negative: arithmetic mod 2^64 is fine */
        for (; b < nbits; b += q) sv[b >> 6] &= ~((u64)1 << (b & 63));
    }
}

static void do_segment(worker *w, u64 seg, u64 rec_floor)
{
    u64 K0 = seg * SEG_EVENS;
    i64 J0 = (i64)K0 - (i64)HALO_BITS;
    u64 nw = HALO_WORDS + SEG_WORDS;
#ifdef PROFILE
    u64 t_a = __rdtsc();
#endif
    sieve_odd(w->sv, J0, nw);
#ifdef PROFILE
    u64 t_b = __rdtsc();
    atomic_fetch_add(&prof_sieve, t_b - t_a);
#endif
    w->sv[nw] = 0;

    /* evens of this segment inside [klo, khi] */
    u64 ka = K0 < g_klo ? g_klo : K0;
    u64 kb = K0 + SEG_EVENS - 1 > g_khi ? g_khi : K0 + SEG_EVENS - 1;

    /* primes counted: odd m in [lo+1, hi-1] <-> j in [klo, khi-1] */
    {
        u64 ja = ka, jb = kb < g_khi ? kb : g_khi - 1; /* inclusive */
        if (jb >= ja && g_khi > 0) {
            for (u64 j = ja; j <= jb;) {
                u64 b = j - (u64)J0;
                if ((b & 63) == 0 && j + 63 <= jb) {
                    w->st.primes += __builtin_popcountll(w->sv[b >> 6]);
                    j += 64;
                } else {
                    w->st.primes += (w->sv[b >> 6] >> (b & 63)) & 1;
                    j++;
                }
            }
        }
    }

    /* covered bitmap: bits outside [ka, kb] pre-set */
    u64 *cov = w->cov;
    u64 uncovered = 0;
    for (u64 i = 0; i < SEG_WORDS; i++) {
        u64 c = 0;
        u64 kbase = K0 + 64 * i;
        if (kbase + 63 < ka || kbase > kb) c = ~(u64)0;
        else if (kbase < ka || kbase + 63 > kb)
            for (int t = 0; t < 64; t++)
                if (kbase + t < ka || kbase + t > kb) c |= (u64)1 << t;
        cov[i] = c;
        uncovered += __builtin_popcountll(~c);
    }

    w->nlate = 0;
    size_t pi = 0;

    /* n = 4 = 2 + 2: the only even with minimal p = 2 (n-2 is even otherwise) */
    if (K0 == 0 && ka <= 2 && kb >= 2) {
        cov[0] |= (u64)1 << 2;
        uncovered--;
        note(&w->st, 4, 2);
        if (2 >= rec_floor) late_push(w, 4, 2);
    }

    /* Dense phase: while nearly every word still has an uncovered even, sweep
     * all words with no active list.  Byte-offset unaligned loads plus a
     * funnel shift; gcc vectorizes this with AVX-512.  Only used for p below
     * the record floor, so no per-n bookkeeping is needed here. */
    {
        const unsigned char *sb = (const unsigned char *)w->sv;
        for (; pi < npp && uncovered > SEG_WORDS; pi++) {
            u64 p = pp[pi];
            if (p >= rec_floor) break;
            u64 base = HALO_BITS - (p + 1) / 2;
            const unsigned char *src = sb + (base >> 3);
            unsigned r = base & 7;
            u64 cnt = 0;
            for (u64 i = 0; i < SEG_WORDS; i++) {
                u64 a, b;
                memcpy(&a, src + 8 * i, 8);
                memcpy(&b, src + 8 * i + 8, 8);
                u64 m = (a >> r) | ((b << 1) << (63 - r));
                u64 nw_ = m & ~cov[i];
                cov[i] |= nw_;
                cnt += (u64)__builtin_popcountll(nw_);
            }
            uncovered -= cnt;
            w->st.evens += cnt;
            w->st.sum_p += p * cnt;
            w->st.hist[pi + 1] += cnt;
        }
    }
#ifdef PROFILE
    u64 t_c = __rdtsc();
    atomic_fetch_add(&prof_dense, t_c - t_b);
    atomic_fetch_add(&prof_npass_d, pi);
#endif
    size_t na = 0;
    for (u64 i = 0; i < SEG_WORDS; i++)
        if (cov[i] != ~(u64)0) w->act[na++] = (uint32_t)i;
#ifdef PROFILE
    size_t pi0 = pi;
#endif

    for (; pi < npp && na; pi++) {
        u64 p = pp[pi];
        u64 base = HALO_BITS - (p + 1) / 2; /* sieve bit for cov bit 0 */
        const unsigned char *src = (const unsigned char *)w->sv + (base >> 3);
        unsigned r = base & 7;
        size_t o = 0;
        for (size_t t = 0; t < na; t++) {
            u64 i = w->act[t];
            u64 a, b2;
            memcpy(&a, src + 8 * i, 8);
            memcpy(&b2, src + 8 * i + 8, 8);
            u64 m = (a >> r) | ((b2 << 1) << (63 - r));
            u64 nw_ = m & ~cov[i];
            if (nw_) {
                cov[i] |= nw_;
                int c = __builtin_popcountll(nw_);
                w->st.evens += c;
                w->st.sum_p += p * (u64)c;
                w->st.hist[pi + 1] += c;
                if (p >= rec_floor) {
                    u64 bits = nw_;
                    while (bits) {
                        int tb = __builtin_ctzll(bits);
                        bits &= bits - 1;
                        late_push(w, 2 * (K0 + 64 * i + tb), p);
                    }
                }
            }
            if (cov[i] != ~(u64)0) w->act[o++] = (uint32_t)i;
        }
        na = o;
    }
#ifdef PROFILE
    atomic_fetch_add(&prof_sparse, __rdtsc() - t_c);
    atomic_fetch_add(&prof_npass_s, pi - pi0);
    atomic_fetch_add(&prof_late, w->nlate);
#endif
    /* anything left needs p > PMAX: Miller-Rabin fallback */
    for (size_t t = 0; t < na; t++) {
        u64 i = w->act[t];
        u64 bits = ~cov[i];
        while (bits) {
            int tb = __builtin_ctzll(bits);
            bits &= bits - 1;
            u64 n = 2 * (K0 + 64 * i + tb);
            u64 p = minp_mr_from(n, npp);
            w->st.fallback++;
            if (!p) {
                if (!w->st.fail || n < w->st.fail_n) w->st.fail_n = n;
                w->st.fail++;
                continue;
            }
            note(&w->st, n, p);
            late_push(w, n, p);
        }
    }

#ifdef PROFILE
    atomic_fetch_add(&prof_cover, __rdtsc() - t_b);
#endif
    /* Local record chain and segment maximum.  Every n of this segment with
     * minimal p >= rec_floor is in w->late, and rec_floor never exceeds the
     * maximum over the run's first segment, so the run maximum and all
     * records are determined by these lists. */
    if (w->nlate) qsort(w->late, w->nlate, sizeof(pair), cmp_pair);
    for (size_t t = 0; t < w->nlate; t++) {
        u64 p = w->late[t].p, n = w->late[t].n;
        if (p > w->st.max_p || (p == w->st.max_p && n < w->st.max_n)) { w->st.max_p = p; w->st.max_n = n; }
    }
    segrec *sr = &g_segrec[seg - g_seg0];
    sr->rec_floor = rec_floor;
    sr->nrec = 0;
    u64 best = 0;
    size_t cnt = 0;
    for (size_t t = 0; t < w->nlate; t++)
        if (w->late[t].p > best) { best = w->late[t].p; cnt++; }
    sr->rec = malloc((cnt ? cnt : 1) * sizeof(pair));
    best = 0;
    for (size_t t = 0; t < w->nlate; t++)
        if (w->late[t].p > best) { best = w->late[t].p; sr->rec[sr->nrec++] = w->late[t]; }
}

static u64 g_floor;

static void worker_alloc(worker *w)
{
    w->sv = aligned_alloc(64, (HALO_WORDS + SEG_WORDS + 8 + 7) / 8 * 64); /* size: multiple of 64 bytes */
    memset(w->sv, 0, (HALO_WORDS + SEG_WORDS + 8) * 8);
    w->cov = aligned_alloc(64, (SEG_WORDS + 7) / 8 * 64);
    w->act = malloc(SEG_WORDS * sizeof(uint32_t));
}

static void *sieve_thread(void *arg)
{
    worker *w = arg;
    if (!w->sv) worker_alloc(w);
    for (;;) {
        u64 s = atomic_fetch_add(&g_next, 1);
        if (s >= g_nseg) break;
        do_segment(w, g_seg0 + s, g_floor);
    }
    free(w->sv); free(w->cov); free(w->act); free(w->late);
    return NULL;
}

/* ---------------------------------------------------------------------- */
/* MR mode: contiguous blocks of evens per task, record chain per block    */

#define MR_BLOCK ((u64)1 << 16)

static void *mr_thread(void *arg)
{
    worker *w = arg;
    for (;;) {
        u64 s = atomic_fetch_add(&g_next, 1);
        if (s >= g_nseg) break;
        u64 ka = g_klo + s * MR_BLOCK;
        u64 kb = ka + MR_BLOCK - 1;
        if (kb > g_khi) kb = g_khi;
        segrec *sr = &g_segrec[s];
        sr->rec_floor = 0;
        size_t cap = 8;
        sr->rec = malloc(cap * sizeof(pair));
        sr->nrec = 0;
        u64 best = 0;
        for (u64 k = ka; k <= kb; k++) {
            u64 n = 2 * k;
            u64 p = minp_mr(n);
            if (!p) {
                if (!w->st.fail || n < w->st.fail_n) w->st.fail_n = n;
                w->st.fail++;
                continue;
            }
            if (p > PMAX) w->st.fallback++;
            note(&w->st, n, p);
            if (p > best) {
                best = p;
                if (sr->nrec == cap) sr->rec = realloc(sr->rec, (cap *= 2) * sizeof(pair));
                sr->rec[sr->nrec++] = (pair){n, p};
            }
        }
    }
    return NULL;
}

/* ---------------------------------------------------------------------- */

static u64 parse_u64(const char *s)
{
    char *e;
    if (strpbrk(s, "eE")) {
        /* a*10^b exactly, a integer */
        u64 a = strtoull(s, &e, 10);
        if (*e != 'e' && *e != 'E') goto bad;
        unsigned long b = strtoul(e + 1, &e, 10);
        if (*e) goto bad;
        while (b--) {
            if (a > UINT64_MAX / 10) goto bad;
            a *= 10;
        }
        return a;
    }
    u64 v = strtoull(s, &e, 10);
    if (*e) goto bad;
    return v;
bad:
    fprintf(stderr, "bad number: %s\n", s);
    exit(1);
}

static double now(void)
{
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec + t.tv_nsec * 1e-9;
}

int main(int argc, char **argv)
{
    if (argc < 4) {
        fprintf(stderr, "usage: %s sieve|mr LO HI [threads] [--hist]\n", argv[0]);
        return 1;
    }
    int mr = !strcmp(argv[1], "mr");
    if (!mr && strcmp(argv[1], "sieve")) { fprintf(stderr, "mode must be sieve or mr\n"); return 1; }
    g_lo = parse_u64(argv[2]);
    g_hi = parse_u64(argv[3]);
    int nth = 4;
    int want_hist = 0;
    u64 prior = 0; /* max minimal p over [4, LO), if known from an earlier run */
    for (int a = 4; a < argc; a++) {
        if (!strcmp(argv[a], "--hist")) want_hist = 1;
        else if (!strcmp(argv[a], "--prior-max") && a + 1 < argc) prior = parse_u64(argv[++a]);
        else nth = atoi(argv[a]);
    }
    if ((g_lo & 1) || (g_hi & 1) || g_lo < 4 || g_hi < g_lo || g_hi >= ((u64)1 << 63)) {
        fprintf(stderr, "need even 4 <= LO <= HI < 2^63\n");
        return 1;
    }
    if (nth < 1) nth = 1;
    g_klo = g_lo / 2;
    g_khi = g_hi / 2;

    double t0 = now();
    u64 sq = isqrt64(g_hi + 1) + 1;
    make_base_primes(mr ? PMAX + 1 : sq);
    make_pattern();

    if (mr) {
        g_seg0 = 0;
        g_nseg = (g_khi - g_klo) / MR_BLOCK + 1;
    } else {
        g_seg0 = g_klo / SEG_EVENS;
        g_nseg = g_khi / SEG_EVENS - g_seg0 + 1;
    }
    g_segrec = calloc(g_nseg, sizeof(segrec));
    atomic_store(&g_next, 0);

    worker *ws = calloc(nth, sizeof(worker));
    pthread_t *th = malloc(nth * sizeof(pthread_t));
    for (int i = 0; i < nth; i++) stats_init(&ws[i].st);
    if (!mr) {
        worker_alloc(&ws[0]);
        do_segment(&ws[0], g_seg0, 0);
        g_floor = ws[0].st.max_p;
        atomic_store(&g_next, 1);
    }
    for (int i = 0; i < nth; i++) {
        pthread_create(&th[i], NULL, mr ? mr_thread : sieve_thread, &ws[i]);
    }
    stats tot;
    stats_init(&tot);
    for (int i = 0; i < nth; i++) {
        pthread_join(th[i], NULL);
        stats_add(&tot, &ws[i].st);
    }
    double el = now() - t0;

    /* merge record chains in order */
    pair *rec = NULL;
    size_t nrec = 0, caprec = 0;
    u64 run = prior;
    const int rec_ok = 1; /* by construction; see the comment at the top */
    for (u64 s = 0; s < g_nseg; s++) {
        segrec *sr = &g_segrec[s];
        for (size_t t = 0; t < sr->nrec; t++)
            if (sr->rec[t].p > run) {
                run = sr->rec[t].p;
                if (nrec == caprec) rec = realloc(rec, (caprec = caprec ? 2 * caprec : 64) * sizeof(pair));
                rec[nrec++] = sr->rec[t];
            }
        free(sr->rec);
    }

    u64 expect = g_khi - g_klo + 1;
    int ok = tot.fail == 0 && tot.evens == expect;
    printf("{\n");
    printf("  \"mode\": \"%s\",\n", mr ? "mr" : "sieve");
    printf("  \"lo\": %" PRIu64 ",\n  \"hi\": %" PRIu64 ",\n", g_lo, g_hi);
    printf("  \"evens_expected\": %" PRIu64 ",\n  \"evens_verified\": %" PRIu64 ",\n", expect, tot.evens);
    printf("  \"counterexample_candidates\": %" PRIu64 ",\n", tot.fail);
    if (tot.fail) printf("  \"first_candidate\": %" PRIu64 ",\n", tot.fail_n);
    printf("  \"needed_p_above_%u\": %" PRIu64 ",\n", PMAX, tot.fallback);
    printf("  \"sum_min_p\": %" PRIu64 ",\n", tot.sum_p);
    printf("  \"max_min_p\": %" PRIu64 ",\n  \"max_min_p_first_n\": %" PRIu64 ",\n", tot.max_p, tot.max_n);
    if (!mr) printf("  \"primes_in_(lo,hi]\": %" PRIu64 ",\n", tot.primes);
    printf("  \"records_complete\": %s,\n", rec_ok ? "true" : "false");
    printf("  \"prior_max\": %" PRIu64 ",\n", prior);
    printf("  \"records_note\": \"n in [lo,hi] whose minimal p exceeds prior_max and every earlier n in [lo,hi]\",\n");
    printf("  \"records\": [");
    for (size_t i = 0; i < nrec; i++) printf("%s[%" PRIu64 ", %" PRIu64 "]", i ? ", " : "", rec[i].n, rec[i].p);
    printf("],\n");
    if (want_hist) {
        printf("  \"hist_min_p\": {");
        int first = 1;
        for (size_t i = 0; i < hist_len(); i++)
            if (tot.hist[i]) {
                u64 p = i == 0 ? 2 : i <= npp ? pp[i - 1] : 0;
                printf("%s\"%" PRIu64 "\": %" PRIu64, first ? "" : ", ", p, tot.hist[i]);
                first = 0;
            }
        printf("},\n");
    }
    {
        /* digest of the histogram so two runs can be compared without --hist */
        u64 h = 1469598103934665603ULL;
        for (size_t i = 0; i < hist_len(); i++) { h ^= tot.hist[i] + 0x9e3779b97f4a7c15ULL * (i + 1); h *= 1099511628211ULL; }
        printf("  \"hist_digest\": \"%016" PRIx64 "\",\n", h);
    }
    printf("  \"threads\": %d,\n  \"seconds\": %.3f,\n", nth, el);
    printf("  \"evens_per_second\": %.4g,\n", tot.evens / (el > 0 ? el : 1e-9));
#ifdef PROFILE
    printf("  \"prof_sieve_Gcyc\": %.2f, \"prof_cover_Gcyc\": %.2f, \"dense\": %.2f, \"sparse\": %.2f, \"passes_d\": %llu, \"passes_s\": %llu, \"late\": %llu,\n", prof_sieve / 1e9, prof_cover / 1e9, prof_dense / 1e9, prof_sparse / 1e9, (unsigned long long)prof_npass_d, (unsigned long long)prof_npass_s, (unsigned long long)prof_late);
#endif
    printf("  \"verified\": %s\n}\n", ok ? "true" : "false");
    return ok ? 0 : 2;
}
