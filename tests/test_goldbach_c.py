"""Cross-check the C verifier against a pure-Python reference.

Builds src/goldbach.c twice: with the production segment size and with a
tiny segment (SEG_LOG2=7, 128 evens) so that segment edges, halos, partial
first/last segments and the record merge are exercised on small inputs.

Run: python3 -m unittest tests.test_goldbach_c -v
"""
import json
import random
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "src" / "goldbach.c"


def build(tmp, seg_log2=None, extra=()):
    out = Path(tmp) / f"goldbach_{seg_log2 or 'default'}{'_'.join(('',) + tuple(extra)).replace('-D', '')}"
    cmd = ["gcc", "-O2", "-Wall", "-Werror", *extra, "-o", str(out), str(SRC), "-lpthread", "-lm"]
    if seg_log2:
        cmd.insert(1, f"-DSEG_LOG2={seg_log2}")
    subprocess.run(cmd, check=True)
    return out


def run(exe, mode, lo, hi, threads=3):
    p = subprocess.run([str(exe), mode, str(lo), str(hi), str(threads), "--hist"],
                       capture_output=True, text=True)
    return p.returncode, json.loads(p.stdout)


def ref_sieve(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(range(i * i, n + 1, i)))
    return s


class Reference:
    def __init__(self, limit):
        self.s = ref_sieve(limit)
        self.primes = [i for i in range(limit + 1) if self.s[i]]

    def minp(self, n):
        for p in self.primes:
            if p > n // 2:
                return 0
            if self.s[n - p]:
                return p

    def summary(self, lo, hi):
        hist, total, best, best_n, recs, run_max = {}, 0, 0, 0, [], 0
        for n in range(lo, hi + 1, 2):
            p = self.minp(n)
            assert p, n
            hist[str(p)] = hist.get(str(p), 0) + 1
            total += p
            if p > best:
                best, best_n = p, n
            if p > run_max:
                run_max = p
                recs.append([n, p])
        primes = sum(self.s[lo - 1:hi + 1])  # primes in (lo-2, hi]
        return dict(sum_min_p=total, max_min_p=best, max_min_p_first_n=best_n,
                    hist_min_p=hist, records=recs, primes=primes,
                    evens=(hi - lo) // 2 + 1)


class TestGoldbachC(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.exe = build(cls.tmp.name)
        cls.tiny = build(cls.tmp.name, 7)
        # tiny segments AND tiny sieve blocks: every prime >= 256 takes the
        # large-prime path, whose offsets carry across consecutive segments
        cls.carry = build(cls.tmp.name, 7, ("-DBLOCK_LOG2=8", "-DSEG_BATCH=5"))
        cls.ref = Reference(300_000)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def check(self, exe, mode, lo, hi):
        rc, got = run(exe, mode, lo, hi)
        want = self.ref.summary(lo, hi)
        ctx = f"{exe.name} {mode} {lo} {hi}"
        self.assertEqual(rc, 0, ctx)
        self.assertTrue(got["verified"], ctx)
        self.assertEqual(got["evens_verified"], want["evens"], ctx)
        self.assertEqual(got["counterexample_candidates"], 0, ctx)
        self.assertEqual(got["sum_min_p"], want["sum_min_p"], ctx)
        self.assertEqual(got["max_min_p"], want["max_min_p"], ctx)
        self.assertEqual(got["max_min_p_first_n"], want["max_min_p_first_n"], ctx)
        self.assertEqual(got["hist_min_p"], want["hist_min_p"], ctx)
        if mode == "sieve":
            self.assertEqual(got["primes_in_(lo-2,hi]"], want["primes"], ctx)
        if got["records_complete"]:
            self.assertEqual(got["records"], want["records"], ctx)
        return got

    def test_full_small_ranges(self):
        for hi in (4, 6, 8, 10, 100, 1000, 65536, 200_000):
            for exe in (self.exe, self.tiny, self.carry):
                for mode in ("sieve", "mr"):
                    self.check(exe, mode, 4, hi)

    def test_records_complete_from_4(self):
        got = self.check(self.exe, "sieve", 4, 200_000)
        self.assertTrue(got["records_complete"])

    def test_random_subranges(self):
        rng = random.Random(20261224)
        for _ in range(40):
            a = rng.randrange(4, 299_000) & ~1
            b = min(300_000, a + rng.randrange(0, 3000)) & ~1
            for exe in (self.exe, self.tiny, self.carry):
                self.check(exe, "sieve", a, b)
            self.check(self.exe, "mr", a, b)

    def test_tiny_segment_edges(self):
        # with 128 evens per segment, n = 256*s is a segment boundary
        for s in (1, 2, 3, 17, 100, 1000):
            e = 256 * s
            for lo, hi in ((e - 2, e), (e, e), (e, e + 2), (max(4, e - 256), e + 254), (max(4, e - 2000), e + 2000)):
                self.check(self.tiny, "sieve", lo, hi)

    def test_rejects_bad_input(self):
        for args in (("sieve", "3", "10"), ("sieve", "2", "10"), ("sieve", "10", "4"), ("mr", "4", "11")):
            p = subprocess.run([str(self.exe), *args], capture_output=True)
            self.assertNotEqual(p.returncode, 0, args)

    def test_sieve_and_mr_agree_mid_range(self):
        # beyond the Python reference: compare the two C methods only
        for lo, hi in ((10**9, 10**9 + 2_000_000), (2**32 - 1_000_000, 2**32 + 1_000_000)):
            _, a = run(self.exe, "sieve", lo, hi)
            _, b = run(self.exe, "mr", lo, hi)
            _, c = run(self.tiny, "sieve", lo, lo + 20_000)
            _, d = run(self.exe, "mr", lo, lo + 20_000)
            _, e = run(self.carry, "sieve", lo, lo + 200_000)
            _, f = run(self.exe, "mr", lo, lo + 200_000)
            for k in ("sum_min_p", "hist_min_p", "max_min_p", "max_min_p_first_n", "evens_verified"):
                self.assertEqual(a[k], b[k], (lo, k))
                self.assertEqual(c[k], d[k], (lo, k))
                self.assertEqual(e[k], f[k], (lo, k))


if __name__ == "__main__":
    unittest.main()
