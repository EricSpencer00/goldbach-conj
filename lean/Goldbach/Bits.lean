import Goldbach.Basic

/-!
# A bit-parallel Goldbach checker that the kernel can run, proved sound

The C program's idea, on whole numbers used as bit sets:

* `composites N` has bit `m` set for every odd composite `m ≤ N` (plus bits
  0 and 1). It is built from `mulMask N d`, the multiples `d*d, d*d + d, …`
  of each odd `d` with `d * d ≤ N`. Each mask is made by doubling (`blk`), so
  it costs `O(log N)` big-number operations.
* `primesMask N` = bits `≤ N` that are not in `composites N`. Proved:
  every odd set bit is prime (`primesMask_odd_prime`). Only this direction
  is needed, so the masks never have to be proved exact.
* `cov P S` = OR of `P <<< p` over the small primes `p ∈ S`: bit `n` is set
  iff `n - p` is (in `P`) for some `p ∈ S`.
* `checkBits N B` compares `cov` with the mask of even `n ∈ [6, N]`.

`checkBits_sound : checkBits N B = true → UpTo N`.

Lean's kernel evaluates `Nat` `+ - * / % ^ &&& ||| ^^^ <<< >>> ==` with GMP,
so `decide +kernel` can run `checkBits` for large `N` while trusting only
the kernel.
-/

namespace Goldbach

/-- Bits exactly at `j * d` for `j < 2 ^ k` (we only prove they are set). -/
def blk (d : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => let b := blk d k; b ||| (b <<< (2 ^ k * d))

theorem blk_bit (d : Nat) : ∀ k j, j < 2 ^ k → (blk d k).testBit (j * d) = true := by
  intro k
  induction k with
  | zero =>
    intro j hj
    have : j = 0 := by simp at hj; omega
    subst this; simp [blk]
  | succ k ih =>
    intro j hj
    simp only [blk, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    by_cases h : j < 2 ^ k
    · exact Or.inl (ih j h)
    · right
      have hp : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      refine ⟨Nat.mul_le_mul_right d (by omega), ?_⟩
      rw [← Nat.sub_mul]
      exact ih (j - 2 ^ k) (by omega)

/-- Bits at `d*d + j*d` for `j < 2 ^ (log2 (N / d) + 1)`: all multiples `m` of `d`
with `d * d ≤ m ≤ N` (and possibly more above `N`). -/
def mulMask (N d : Nat) : Nat := blk d (Nat.log2 (N / d) + 1) <<< (d * d)

theorem mulMask_bit {N d m : Nat} (hd : 0 < d) (hdm : d ∣ m) (hdd : d * d ≤ m) (hm : m ≤ N) :
    (mulMask N d).testBit m = true := by
  obtain ⟨c, rfl⟩ := hdm
  simp only [mulMask, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hdd, ?_⟩
  have hcd : d ≤ c := Nat.le_of_mul_le_mul_left hdd hd
  have hcN : c ≤ N / d := (Nat.le_div_iff_mul_le hd).2 (by rw [Nat.mul_comm]; exact hm)
  have : d * c - d * d = (c - d) * d := by rw [← Nat.mul_sub, Nat.mul_comm]
  rw [this]
  exact blk_bit d _ (c - d) (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le c d) hcN) Nat.lt_log2_self)

/-- `acc` OR the `mulMask N d` for `d = d₀, d₀ + 2, …` while `d * d ≤ N` (at most
`fuel` terms). Tail-recursive, so only one big accumulator is live at a time. -/
def compAcc (N : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | f + 1, d, acc => if N < d * d then acc else compAcc N f (d + 2) (acc ||| mulMask N d)

theorem compAcc_mono (N m : Nat) : ∀ f d acc, acc.testBit m = true →
    (compAcc N f d acc).testBit m = true := by
  intro f
  induction f with
  | zero => intro d acc h; exact h
  | succ f ih =>
    intro d acc h
    unfold compAcc
    split
    · exact h
    · exact ih _ _ (by rw [Nat.testBit_or, h, Bool.true_or])

theorem compAcc_bit (N : Nat) : ∀ f d acc e m, d ≤ e → e % 2 = d % 2 → e < d + 2 * f → 0 < d →
    e ∣ m → e * e ≤ m → m ≤ N → (compAcc N f d acc).testBit m = true := by
  intro f
  induction f with
  | zero => intro d acc e m h1 _ h3; omega
  | succ f ih =>
    intro d acc e m hde hpar hef hd hem hee hmN
    unfold compAcc
    have hdd : d * d ≤ e * e := Nat.mul_le_mul hde hde
    rw [if_neg (by omega)]
    by_cases h : e = d
    · subst h
      exact compAcc_mono N m _ _ _ (by rw [Nat.testBit_or, mulMask_bit hd hem hee hmN, Bool.or_true])
    · exact ih (d + 2) _ e m (by omega) (by omega) (by omega) (by omega) hem hee hmN

/-- Odd composites `≤ N` (and more), plus bits 0 and 1. -/
def composites (N : Nat) : Nat := compAcc N N 3 3

/-- Bits `m ≤ N` not marked composite. -/
def primesMask (N : Nat) : Nat :=
  let T := 2 ^ (N + 1) - 1
  T ^^^ (T &&& composites N)

theorem odd_of_dvd_odd {d m : Nat} (h : d ∣ m) (hm : m % 2 = 1) : d % 2 = 1 := by
  obtain ⟨c, rfl⟩ := h
  rw [Nat.mul_mod] at hm
  rcases Nat.mod_two_eq_zero_or_one d with h | h
  · rw [h] at hm; simp at hm
  · exact h

theorem primesMask_odd_prime {N m : Nat} (h : (primesMask N).testBit m = true) (hodd : m % 2 = 1) :
    IsPrime m := by
  simp only [primesMask, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one] at h
  have hmN : m < N + 1 := by
    cases hlt : decide (m < N + 1) <;> simp_all
  have hc : (composites N).testBit m = false := by
    cases hc : (composites N).testBit m <;> simp_all
  -- bits 0 and 1 are set in `composites`, so m ≥ 2
  have hm2 : 2 ≤ m := by
    rcases Nat.lt_or_ge m 2 with hlt | hge
    · exfalso
      have : (composites N).testBit m = true := by
        apply compAcc_mono
        have : m = 0 ∨ m = 1 := by omega
        rcases this with rfl | rfl <;> decide
      rw [hc] at this; exact Bool.false_ne_true this
    · exact hge
  refine ⟨hm2, fun a ⟨b, hab⟩ => ?_⟩
  by_cases ha1 : a = 1
  · exact Or.inl ha1
  by_cases ham : a = m
  · exact Or.inr ham
  exfalso
  have ha0 : a ≠ 0 := by rintro rfl; simp at hab; omega
  have hb0 : b ≠ 0 := by rintro rfl; simp at hab; omega
  have hb1 : b ≠ 1 := by rintro rfl; simp at hab; exact ham hab.symm
  obtain ⟨d, hd2, hdd, hdm⟩ := small_factor hab (by omega) (by omega)
  have hdodd := odd_of_dvd_odd hdm hodd
  have hdm' : d ≤ m := Nat.le_of_dvd (by omega) hdm
  have : (composites N).testBit m = true :=
    compAcc_bit N N 3 3 d m (by omega) (by omega) (by omega) (by omega) hdm hdd (by omega)
  rw [hc] at this; exact Bool.false_ne_true this

/-- `acc` OR the `P <<< p` over `p ∈ S` (tail-recursive). -/
def cov (P : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | p :: ps, acc => cov P ps (acc ||| (P <<< p))

theorem cov_bit (P : Nat) : ∀ S acc n, (cov P S acc).testBit n = true →
    acc.testBit n = true ∨ ∃ p, p ∈ S ∧ p ≤ n ∧ P.testBit (n - p) = true := by
  intro S
  induction S with
  | nil => intro acc n h; exact Or.inl h
  | cons p ps ih =>
    intro acc n h
    rcases ih _ n h with h | ⟨q, hq, h⟩
    · simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at h
      rcases h with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨p, List.mem_cons_self .., h1, h2⟩
    · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, h⟩

/-- Even `n` with `6 ≤ n ≤ N` (and possibly more). -/
def evensMask (N : Nat) : Nat := (blk 2 (Nat.log2 N + 1) <<< 6) &&& (2 ^ (N + 1) - 1)

theorem evensMask_bit {N n : Nat} (h6 : 6 ≤ n) (hn : n ≤ N) (he : n % 2 = 0) :
    (evensMask N).testBit n = true := by
  simp only [evensMask, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨h6, ?_⟩, by omega⟩
  have : n - 6 = (n - 6) / 2 * 2 := by omega
  rw [this]
  exact blk_bit 2 _ _ (Nat.lt_of_le_of_lt (by omega) (Nat.lt_log2_self (n := N)))

/-- Odd primes below `B`. -/
def smallPrimes (B : Nat) : List Nat := (List.range B).filter (fun p => primeB p && p % 2 == 1)

/-- Every even `n ∈ [6, N]` is `p + (n - p)` with `p < B` prime and `n - p` in `primesMask N`. -/
def checkBits (N B : Nat) : Bool :=
  let E := evensMask N
  (cov (primesMask N) (smallPrimes B) 0 &&& E) == E

theorem checkBits_sound (N B : Nat) (h : checkBits N B = true) : UpTo N := by
  intro n h2 hn he
  by_cases h4 : n = 4
  · subst h4; exact ⟨2, 2, primeB_sound (by decide), primeB_sound (by decide), rfl⟩
  have h6 : 6 ≤ n := by omega
  simp only [checkBits, beq_iff_eq] at h
  have hE := evensMask_bit h6 hn he
  have hc : (cov (primesMask N) (smallPrimes B) 0).testBit n = true := by
    have := congrArg (fun x => x.testBit n) h
    simp only [Nat.testBit_and, hE, Bool.and_true] at this
    exact this
  obtain ⟨p, hpS, hpn, hP⟩ := (cov_bit _ _ 0 n hc).resolve_left (by simp)
  simp only [smallPrimes, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hpS
  obtain ⟨_, hpB, hpodd⟩ := hpS
  have hq := primesMask_odd_prime hP (by omega)
  have : 2 ≤ n - p := hq.1
  exact ⟨p, n - p, primeB_sound hpB, hq, by omega⟩

end Goldbach
