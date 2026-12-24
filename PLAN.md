# Plan: climbing the verified Goldbach bound

## Where the repo started

`goldbach_check.py` / `generate_thru_n.py` sieve `[0, N]` in one Python
`bytearray` and, for every even `n`, scan primes `p` upward until `n - p` is
prime. That reached `N = 10^9` in ~470 s and a 12 GB text dump. Memory is
`O(N)`, the work is single-threaded Python, and nothing independently
re-checks the result.

The README calls this "a simple proof of the Goldbach Conjecture for numbers 4
through 1 billion". That is a *finite verification*, which is all any
computation can give. The conjecture itself (every even `n > 2` is a sum of
two primes) is **open**. Nothing in this repository proves it, and nothing
should claim to.

## The known frontier

Oliveira e Silva, Herzog and Pardi (Math. Comp. 83 (2014) 2033–2060) verified
every even `n <= 4·10^18`, using cache-tuned segmented sieves on many machines
over several years. Their largest *minimal* partition below `4·10^18` uses
`p = 9781` (n = 3 325 581 707 333 960 528). A single 4-core container cannot
reach `4·10^18` contiguously: at even 10^10 n/s that is ~13 years. So the
honest goals are:

1. Make the contiguous bound as large as the hardware allows, quickly and
   reproducibly.
2. Make every result checkable against *independent* evidence (a second
   algorithm, and the published record tables).
3. Spot-check windows at and beyond `4·10^18` with a method that does not
   depend on a sieve at all. These windows are **not** a contiguous extension
   of the record, and are reported as such.
4. Put the exact claims in a machine-checked Lean file: the conjecture as an
   unproved `Prop`, a kernel-checked verification for small `N`, and a
   machine-checked proof that the checker's algorithm is sound.

## Approach chosen

**Segmented, bit-parallel checker in C (`src/goldbach.c`).**

* Odd-only segmented sieve of Eratosthenes, segment sized to L2. Memory is
  `O(sqrt(N) + segment)`, so the bound is limited by time, not RAM.
* Index evens by `k = n/2` and odd numbers `m` by `(m-1)/2`. Then
  "`n - p` is prime" for odd `p` is the prime bitmap shifted by `(p+1)/2`.
  So for a whole segment, OR the shifted bitmaps for `p = 3, 5, 7, ...`
  64 evens at a time until every bit is set. The sieve is reused for every
  `p`, so the per-`n` work is a few word operations.
* Once few evens remain, switch to per-`n` lookups for larger `p`. If none
  is found within the sieved margin, fall back to a deterministic 64-bit
  Miller–Rabin test (never needed so far, but it keeps the checker total).
* Each worker thread owns whole segments; results are merged in order.
* Output per run: the range, the number of evens, the number of primes sieved
  (checked against known `pi(x)`), `sum of minimal p` (a checksum), the
  histogram of minimal `p`, and the records of minimal `p`.

**Independent cross-check (`--mode mr`).** For every `n`, trial `p` upward
and test `n - p` with deterministic Miller–Rabin. Shares no sieve code. It
computes the *same minimal `p`*, so its checksum and histogram must match the
sieve's exactly on overlapping ranges. It is also how windows near `4·10^18`
are spot-checked.

**External anchors.** `pi(10^k)` values, and the published table of records
of minimal Goldbach partitions (OEIS A025018/A025019, Oliveira e Silva's
table) must be reproduced exactly.

**Lean (`lean/`).** Core Lean 4 only (Mathlib's download hosts are not
reachable from here):

* `Goldbach : Prop`, stated, not proved.
* `GoldbachUpTo N`, and a computable checker with a proof that
  `check N = true → GoldbachUpTo N`.
* `GoldbachUpTo N` for a concrete `N` by kernel evaluation (`decide`), and,
  separately labelled, a larger `N` via `native_decide` (trusts the compiler).
* A soundness proof of the *coverage* idea the C code uses: if every even `n`
  in a range has some `p` with `p` and `n - p` prime, Goldbach holds there.
  The C program itself is **not** verified; its results are evidence, not
  proof.

## Loop

implement → measure (throughput, n/s) → self-critique (what could make
this answer wrong?) → fix → repeat. The log is in `RESULTS.md`.
