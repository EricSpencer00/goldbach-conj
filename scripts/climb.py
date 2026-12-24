#!/usr/bin/env python3
"""Extend the contiguously verified Goldbach bound, chunk by chunk.

Each chunk [lo, hi] of evens is verified by `goldbach sieve`, with the
running maximum minimal p passed as --prior-max so records stay global.
After each chunk, a random window inside it (seeded by the chunk) is
re-verified by the independent `goldbach mr` mode and must agree exactly on
the sum and histogram of minimal p.  The ledger is rewritten atomically
after every chunk, so an interrupted climb resumes where it stopped.

Usage:
  python3 scripts/climb.py --to 1e13 [--chunk 1e12] [--threads 4]
  python3 scripts/climb.py --recheck [--threads 3]
  python3 scripts/climb.py --summary
"""
import argparse
import hashlib
import json
import os
import random
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
EXE = ROOT / "build" / "goldbach"
# second build with a different segment and block size, for --recheck
ALT_EXE = ROOT / "build" / "goldbach_alt"
ALT_FLAGS = ["-DSEG_LOG2=20", "-DBLOCK_LOG2=17"]
LEDGER = ROOT / "runs" / "ledger.json"

# pi(10^k): number of primes <= 10^k (OEIS A006880)
PI = {10**6: 78498, 10**7: 664579, 10**8: 5761455, 10**9: 50847534,
      10**10: 455052511, 10**11: 4118054813, 10**12: 37607912018,
      10**13: 346065536839, 10**14: 3204941750802, 10**15: 29844570422669}

AUDIT_EVENS = 200_000


def num(s):
    s = str(s)
    if "e" in s.lower():
        a, b = s.lower().split("e")
        return int(a) * 10 ** int(b)
    return int(s)


def build(exe=EXE, flags=()):
    exe.parent.mkdir(exist_ok=True)
    subprocess.run(["gcc", "-O3", "-march=native", "-Wall", "-Wextra", *flags, "-o", str(exe),
                    str(ROOT / "src" / "goldbach.c"), "-lpthread", "-lm"], check=True)


def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def run(mode, lo, hi, threads, prior=0, hist=False, exe=EXE):
    cmd = [str(exe), mode, str(lo), str(hi), str(threads), "--prior-max", str(prior)]
    if hist:
        cmd.append("--hist")
    p = subprocess.run(cmd, capture_output=True, text=True)
    out = json.loads(p.stdout)
    if p.returncode != 0 or not out["verified"]:
        print(p.stdout, p.stderr, file=sys.stderr)
        raise SystemExit(f"VERIFICATION FAILED on [{lo}, {hi}] ({mode}) - investigate")
    return out


def load():
    if LEDGER.exists():
        return json.loads(LEDGER.read_text())
    return {"description": "Contiguous chunks of even n verified to be sums of two primes. "
                           "Finite computation, not a proof of the conjecture.",
            "chunks": []}


def save(led):
    tmp = LEDGER.with_suffix(".tmp")
    tmp.write_text(json.dumps(led, indent=1) + "\n")
    os.replace(tmp, LEDGER)


def summary(led):
    ch = led["chunks"]
    bound, mx, mxn, evens, primes, secs = 2, 0, 0, 0, 1, 0.0  # primes: just 2
    records = []
    for c in ch:
        assert c["lo"] == bound + 2, "gap in ledger"
        bound = c["hi"]
        evens += c["evens_verified"]
        primes += c["primes_in_(lo-2,hi]"]
        secs += c["seconds"]
        records += c["records"]
        if c["max_min_p"] > mx:
            mx, mxn = c["max_min_p"], c["max_min_p_first_n"]
    return {"verified_through": bound, "evens": evens, "pi_bound": primes,
            "pi_known": PI.get(bound), "max_min_p": mx, "max_min_p_first_n": mxn,
            "records": records, "cpu_wall_seconds": round(secs, 1)}


RECHECK_KEYS = ("evens_verified", "sum_min_p", "hist_digest", "max_min_p",
                "max_min_p_first_n", "primes_in_(lo-2,hi]", "records")


def recheck(led, threads):
    """Re-run every chunk with the alternative build; all evidence must match."""
    build(ALT_EXE, ALT_FLAGS)
    src = sha256(ROOT / "src" / "goldbach.c")
    for c in led["chunks"]:
        if c.get("recheck", {}).get("source_sha256") == src:
            continue
        t = time.time()
        r = run("sieve", c["lo"], c["hi"], threads, c["prior_max"], exe=ALT_EXE)
        bad = [k for k in RECHECK_KEYS if r[k] != c[k]]
        if bad:
            raise SystemExit(f"RECHECK MISMATCH on [{c['lo']}, {c['hi']}]: {bad}")
        c["recheck"] = {"build": " ".join(ALT_FLAGS), "threads": threads, "result": "identical",
                        "seconds": r["seconds"], "source_sha256": src}
        save(led)
        print(f"recheck [{c['lo']:.3e}, {c['hi']:.3e}] identical ({time.time() - t:.0f}s)", flush=True)


def main():
    global LEDGER
    ap = argparse.ArgumentParser()
    ap.add_argument("--to", default="1e12")
    ap.add_argument("--chunk", default="1e12")
    ap.add_argument("--threads", type=int, default=os.cpu_count())
    ap.add_argument("--summary", action="store_true")
    ap.add_argument("--recheck", action="store_true",
                    help="re-verify all ledger chunks with a differently configured build")
    ap.add_argument("--ledger", default=str(LEDGER))
    a = ap.parse_args()
    LEDGER = Path(a.ledger)
    led = load()
    if a.summary:
        print(json.dumps(summary(led), indent=1))
        return
    if a.recheck:
        recheck(led, a.threads)
        return
    build()
    exe_hash = sha256(ROOT / "src" / "goldbach.c")
    target, chunk = num(a.to), num(a.chunk)
    while True:
        s = summary(led)
        lo = s["verified_through"] + 2
        if lo > target:
            break
        hi = min(target, lo - 2 + chunk) if lo > 4 else min(target, chunk)
        prior = s["max_min_p"]
        t = time.time()
        r = run("sieve", lo, hi, a.threads, prior)
        # independent audit window
        rng = random.Random(lo)
        wlo = lo + 2 * rng.randrange(0, max(1, (hi - lo) // 2 - AUDIT_EVENS))
        whi = min(hi, wlo + 2 * (AUDIT_EVENS - 1))
        sv = run("sieve", wlo, whi, 1, hist=True)
        mr = run("mr", wlo, whi, a.threads, hist=True)
        for k in ("evens_verified", "sum_min_p", "hist_min_p", "max_min_p", "max_min_p_first_n"):
            if sv[k] != mr[k]:
                raise SystemExit(f"AUDIT MISMATCH on [{wlo}, {whi}] field {k}")
        entry = {k: r[k] for k in ("lo", "hi", "evens_verified", "sum_min_p", "hist_digest",
                                   "max_min_p", "max_min_p_first_n", "primes_in_(lo-2,hi]",
                                   "records", "seconds", "threads")}
        entry["prior_max"] = prior
        entry["audit_window"] = [wlo, whi, "mr agrees"]
        entry["source_sha256"] = exe_hash
        entry["finished_utc"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
        led["chunks"].append(entry)
        save(led)
        s = summary(led)
        known = s["pi_known"]
        if known is not None and known != s["pi_bound"]:
            raise SystemExit(f"pi({hi}) mismatch: sieve {s['pi_bound']} vs known {known}")
        print(f"[{lo:.3e}, {hi:.3e}] ok in {time.time() - t:.0f}s; "
              f"through {hi:.3e}; max min p {s['max_min_p']} at {s['max_min_p_first_n']}"
              + (f"; pi matches {known}" if known else ""), flush=True)


if __name__ == "__main__":
    main()
