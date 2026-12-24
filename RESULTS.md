# Results and self-critique log

Machine: 4-core Xeon VM (AVX-512), 15 GB RAM, gcc 13, Lean 4.33.0.
"Evens/s" counts even n verified per second of wall time, all 4 cores.

## Headline

* Contiguous verification by the C program: every even n with
  4 ≤ n ≤ **10^13**: 4 999 999 999 999 evens in 59 minutes of verifier wall
  time on 4 cores (`runs/ledger.json`, 100 chunks of 10^11). Largest minimal
  p: 3917, first at n = 8 342 945 544 436.
* Kernel-checked in Lean: every even n ≤ 10^6. With `native_decide`: ≤ 10^7.
* Not proved: the conjecture. Nor is anything above the stated bounds.

## Iterations

All timings on the same machine; "window" is n ∈ [10^12, 1.002·10^12].

| step | change | 4..10^9 | window | note |
|---|---|---|---|---|
| 0 | original Python (`goldbach_check.py` scaled up) | ~470 s | — | from the screenshot in the README |
| 1 | C, segmented odd-only sieve + shifted-bitmap coverage | 0.84 s | 1.75 s | profile: coverage 75%, sieve 25% |
| 2 | dense coverage sweep (vectorized), switch to active list when sparse | | 1.21 s | coverage 8.7 → 3.8 Gcycles |
| 3 | tune dense→sparse switch (≈1 uncovered bit per word) | | 1.11 s | |
| 4 | first segment alone sets the record floor; no per-n work in hot loops | | 0.83 s | late candidates 28 M → 3 M |
| 5 | branch-free byte-offset loads in the sparse loop | | 0.81 s | |
| 6 | pre-sieve primes ≤ 71 by patterns, L1-blocked crossing-off | | 0.75 s | sieve 3.0 → 2.4 Gcycles |
| 7 | parameter sweep (segment 2^20..2^24 evens, block 2^16..2^18 bits) | | 0.75 s | kept 2^22 / 2^18 |

Speed-up over the original at 10^9: about 560×. At 10^12 the verifier does
about 1.3·10^9 evens/s (2.7·10^9 integers/s).

## Checks that the answers are right

1. **Python reference** (`tests/test_goldbach_c.py`): exact match of the
   sum and histogram of minimal p, the first n achieving the maximum, the
   records and the prime count, on full ranges up to 2·10^5 and 40 random
   subranges, for the production build and for a 128-even-segment build
   that puts segment edges everywhere. AddressSanitizer/UBSan clean.
2. **Independent algorithm**: `mr` mode (Miller–Rabin, no sieve) agrees
   exactly with `sieve` mode on a random 200 000-even window of every chunk
   in the ledger, and on fixed windows near 10^9 and 2^32 in the tests.
3. **π(x)**: cumulative prime counts equal π(10^k) for k = 6 … 13
   (37 607 912 018 at 10^12, 346 065 536 839 at 10^13).
4. **Published records of minimal partitions**: 48 records up to 10^13 (counting n = 4).
   The first 43 (6, 12, 30, 98, 220, 308, 556, 992, … , 244 885 595 672 with
   p = 3163, 599 533 546 358 with p = 3457) agree with OEIS A025018/A025019
   as quoted by sources found by search, including an independent census that
   matched the table exactly below 2^38. 3 132 059 294 006 (p = 3463) appears
   in the record table of Richstein, *Math. Comp.* 70 (2001). The last four
   (3 620 821 173 302 / 3529, 4 438 327 672 994 / 3613,
   5 320 503 815 888 / 3769, 8 342 945 544 436 / 3917) could not be
   confirmed: oeis.org and ams.org are not reachable from this environment.
   No table was downloaded and compared mechanically.
5. **Far beyond our bound**: `mr` mode gives minimal p = 9781 for
   n = 3 325 581 707 333 960 528, the largest minimal partition below
   4·10^18 reported by Oliveira e Silva et al.
6. **Double check** (`climb.py --recheck`): every chunk re-run with a
   different segment size (2^20), block size (2^17) and thread count must
   reproduce the sum, histogram digest, maximum, records and prime count
   exactly. (pending; runs after the climb)

## Self-critique: what could still be wrong

* The C program is not formally verified. A sieve bug that marks some
  composite as prime could make a false "n − p is prime" claim. Mitigations:
  π(10^k) matches (a count, which compensating errors could in principle
  preserve), exact minimal-p agreement with Miller–Rabin on audit windows (a
  small sample, about 2·10^-6 of each chunk), and the recheck (catches
  configuration-dependent bugs and transient hardware faults, not bugs common
  to both builds).
* The deterministic Miller–Rabin bases {2, 325, 9375, 28178, 450775, 9780504,
  1795265022} are a published result (Sinclair) relied on, not re-proved.
* Audit windows are pseudo-random with a fixed seed per chunk, so they are
  reproducible but not adversarial.
* The Lean kernel bound (10^6) is limited by the kernel caching every
  intermediate big number, not by the algorithm; `native_decide` goes further
  but trusts the compiler.
* Windows checked near 4·10^18 are spot checks. They do not extend the
  contiguous bound.

## Spot windows at and beyond the 4·10^18 record (Miller–Rabin mode)

Outputs in `runs/spot/`. These are isolated windows checked by one method
(deterministic Miller–Rabin); they do not extend any contiguous bound.

| window | evens | largest minimal p (first n) | time |
|---|---|---|---|
| (4·10^18 − 2·10^8, 4·10^18] | 10^8 | 3583 (3 999 999 999 864 001 136) | 153 s |
| (4·10^18, 4·10^18 + 2·10^8] | 10^8 | 4133 (4 000 000 000 169 717 704) | 142 s |
| [2^63 − 2·10^7, 2^63 − 2] | 10^7 | 3229 (9 223 372 036 835 239 436) | 16 s |
| n = 3 325 581 707 333 960 528 | 1 | 9781, the published maximum below 4·10^18 | 0.01 s |

No counterexample candidates in any window.

## What would climb further

* Bucket sieve for primes larger than the segment (needed past ~10^14).
* Wheel-30 byte layout (as in primesieve) to cut crossing-off cost.
* More hardware. At ~1.3·10^9 evens/s, the 2·10^18 evens below 4·10^18
  would take about 50 years of wall time on this 4-core machine (some 200
  core-years), and more in practice because the sieve slows as n grows.
