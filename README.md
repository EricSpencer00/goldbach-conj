![runs/thru-1b.png](runs/thru-1b.png)

# Goldbach verification

The strong Goldbach conjecture says every even number greater than 2 is the
sum of two primes. **It is an open problem.** No computation can prove it:
a computation can only check it up to some bound, and this repository does
exactly that.

| what | bound | how it is backed |
|---|---|---|
| Lean, kernel-checked | every even n ≤ 10^6 | `lean/Goldbach/Verified.lean` (`upTo_kernel`) |
| Lean, `native_decide` | every even n ≤ 10^7 | same file (`upTo_native`), also trusts Lean's compiler |
| C verifier, this repo | every even n ≤ **10^13** (10,000,000,000,000) | `runs/ledger.json`, run twice with two builds, results identical; evidence, not a formal proof |
| published record | every even n ≤ 4·10^18 | Oliveira e Silva, Herzog, Pardi, *Math. Comp.* 83 (2014) |

The record is far beyond what one 4-core machine can redo (it took many
machines several years). See [PLAN.md](PLAN.md) for the approach and
[RESULTS.md](RESULTS.md) for measurements and the self-critique log.

## The C verifier

```
gcc -O3 -march=native -o build/goldbach src/goldbach.c -lpthread -lm
./build/goldbach sieve 4 1e10        # ~6 s on 4 cores
./build/goldbach mr 1e12 1000000100000   # independent Miller-Rabin check
```

For each even n it finds the **minimal** prime p with n − p prime, and
prints JSON: evens checked, the sum and histogram of minimal p (checksums),
the records of minimal p, and the number of primes found (compared against
known π(x)). Exit status 2 and a `counterexample_candidates` count if any n
fails.

`sieve` mode: odd-only segmented sieve; for a whole segment, "n − p is
prime" is the prime bitmap shifted by (p+1)/2, so 64 evens are tested per
word operation. `mr` mode shares no sieve code: it trials p upward with a
deterministic 64-bit Miller–Rabin test. The two must agree exactly.

## Climbing

```
python3 scripts/climb.py --to 1e13 --chunk 1e11   # resumable; writes runs/ledger.json
python3 scripts/climb.py --recheck                # re-run every chunk with another build
python3 scripts/climb.py --summary
```

Every chunk is audited on a random window by `mr` mode, the cumulative
prime count must equal π(10^k) whenever the bound reaches a power of ten,
and the records must match the published table of minimal Goldbach
partitions (OEIS A025018 / A025019).

## Lean

```
cd lean && lake build     # Lean 4.33, core only; ~20 s, ~5 GB RAM
```

* `Goldbach.Conjecture`: the statement. Not proved.
* `Goldbach.UpTo N`: Goldbach for every even n ≤ N.
* `check_sound`, `checkBits_sound`: two checkers, each proved to imply `UpTo N`.
  `checkBits` is the same shifted-bitmap algorithm as the C program, run on
  whole numbers used as bit sets with the kernel's GMP arithmetic.
* The C program itself is not formally verified.

## Tests

```
python3 -m unittest discover -v
```

## Original scripts

`goldbach_check.py` and `generate_thru_n.py` are the original Python
verifier (to 10^9 in ~470 s, writing every decomposition to a text file).
