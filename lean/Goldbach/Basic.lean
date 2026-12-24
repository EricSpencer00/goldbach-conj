/-!
# Goldbach: what is stated, and what is proved

Core Lean 4 only (no Mathlib), so primality is defined here from scratch.

* `Goldbach.Conjecture` is the strong (binary) Goldbach conjecture.
  It is an **open problem**. This file states it and proves nothing about it
  beyond the reformulation `conjecture_iff_forall_upTo`.
* `Goldbach.UpTo N` says every even `n` with `2 < n ≤ N` is a sum of two primes.
* `Goldbach.check N` is a computable test; `Goldbach.check_sound` proves
  `check N = true → UpTo N`. Concrete instances live in `Goldbach/Verified.lean`.
-/

namespace Goldbach

/-- `n` is prime: at least 2, and its only divisors are 1 and itself. -/
def IsPrime (n : Nat) : Prop := 2 ≤ n ∧ ∀ m, m ∣ n → m = 1 ∨ m = n

/-- The strong Goldbach conjecture. Open; not proved here. -/
def Conjecture : Prop :=
  ∀ n, 2 < n → n % 2 = 0 → ∃ p q, IsPrime p ∧ IsPrime q ∧ p + q = n

/-- Goldbach holds for every even `n` in `(2, N]`. -/
def UpTo (N : Nat) : Prop :=
  ∀ n, 2 < n → n ≤ N → n % 2 = 0 → ∃ p q, IsPrime p ∧ IsPrime q ∧ p + q = n

theorem conjecture_iff_forall_upTo : Conjecture ↔ ∀ N, UpTo N := by
  constructor
  · intro h N n h2 _ he; exact h n h2 he
  · intro h n h2 he; exact h n n h2 (Nat.le_refl n) he

theorem UpTo.mono {M N : Nat} (h : UpTo N) (hMN : M ≤ N) : UpTo M :=
  fun n h2 hn he => h n h2 (Nat.le_trans hn hMN) he

/-! ## A computable primality test, proved sound -/

/-- `true` iff no `e` with `d ≤ e`, `e * e ≤ n` (within `fuel` steps) divides `n`. -/
def noDivFrom (n : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | d, fuel + 1 => if n < d * d then true else if n % d = 0 then false else noDivFrom n (d + 1) fuel

def primeB (n : Nat) : Bool := 2 ≤ n && noDivFrom n 2 n

theorem noDivFrom_spec (n : Nat) :
    ∀ fuel d, noDivFrom n d fuel = true →
      ∀ e, d ≤ e → e < d + fuel → e * e ≤ n → ¬ e ∣ n := by
  intro fuel
  induction fuel with
  | zero => intro d _ e h1 h2; omega
  | succ f ih =>
    intro d h e hde hef hee hdiv
    unfold noDivFrom at h
    by_cases hlt : n < d * d
    · have : d * d ≤ e * e := Nat.mul_le_mul hde hde
      omega
    · rw [if_neg hlt] at h
      by_cases hm : n % d = 0
      · rw [if_pos hm] at h; exact Bool.false_ne_true h
      · rw [if_neg hm] at h
        by_cases hed : e = d
        · subst hed; exact hm (Nat.mod_eq_zero_of_dvd hdiv)
        · exact ih (d + 1) h e (by omega) (by omega) hee hdiv

/-- If `n = a * b` with `2 ≤ a, b`, the smaller factor `d` has `d * d ≤ n`. -/
theorem small_factor {n a b : Nat} (h : n = a * b) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ∃ d, 2 ≤ d ∧ d * d ≤ n ∧ d ∣ n := by
  by_cases hab : a ≤ b
  · exact ⟨a, ha, h ▸ Nat.mul_le_mul_left a hab, ⟨b, h⟩⟩
  · refine ⟨b, hb, ?_, ⟨a, by rw [h, Nat.mul_comm]⟩⟩
    rw [h]; exact Nat.mul_le_mul_right b (by omega)

theorem primeB_sound {n : Nat} (h : primeB n = true) : IsPrime n := by
  unfold primeB at h
  rw [Bool.and_eq_true, decide_eq_true_iff] at h
  obtain ⟨h2, hnd⟩ := h
  refine ⟨h2, fun m ⟨k, hk⟩ => ?_⟩
  -- a proper divisor m (m ≠ 1, m ≠ n) would give a small factor, which noDivFrom excludes
  by_cases hm1 : m = 1
  · exact Or.inl hm1
  by_cases hmn : m = n
  · exact Or.inr hmn
  exfalso
  have hm0 : m ≠ 0 := by rintro rfl; simp at hk; omega
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; omega
  have hk1 : k ≠ 1 := by rintro rfl; simp at hk; exact hmn hk.symm
  obtain ⟨d, hd2, hdd, hdvd⟩ := small_factor hk (by omega) (by omega)
  have hdn : d ≤ n := Nat.le_of_dvd (by omega) hdvd
  exact noDivFrom_spec n n 2 hnd d hd2 (by omega) hdd hdvd

/-! Sanity checks: `IsPrime` is neither vacuous nor too permissive. -/

theorem isPrime_two : IsPrime 2 := primeB_sound (by decide)
theorem isPrime_9781 : IsPrime 9781 := primeB_sound (by decide)
theorem not_isPrime_one : ¬ IsPrime 1 := fun h => by have := h.1; omega
theorem not_isPrime_nine : ¬ IsPrime 9 := fun h => by
  have := h.2 3 ⟨3, rfl⟩; omega
theorem not_isPrime_even {n : Nat} (h4 : 4 ≤ n) (he : n % 2 = 0) : ¬ IsPrime n := fun h => by
  have := h.2 2 (Nat.dvd_of_mod_eq_zero he); omega

/-! ## A computable Goldbach check up to `N`, proved sound -/

/-- Is there a prime `p ≤ n / 2` (searching `p = a, a+1, …`) with `n - p` prime? -/
def hasPartFrom (n : Nat) : Nat → Nat → Bool
  | _, 0 => false
  | p, fuel + 1 => (primeB p && primeB (n - p)) || hasPartFrom n (p + 1) fuel

def hasPart (n : Nat) : Bool := hasPartFrom n 2 n

theorem hasPartFrom_sound (n : Nat) :
    ∀ fuel p, hasPartFrom n p fuel = true → ∃ a b, IsPrime a ∧ IsPrime b ∧ a + b = n := by
  intro fuel
  induction fuel with
  | zero => intro p h; exact absurd h Bool.false_ne_true
  | succ f ih =>
    intro p h
    unfold hasPartFrom at h
    rw [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨hp, hq⟩ | h
    · have pp := primeB_sound hp
      have pq := primeB_sound hq
      -- n - p ≥ 2, so the subtraction is exact
      have : 2 ≤ n - p := pq.1
      exact ⟨p, n - p, pp, pq, by omega⟩
    · exact ih (p + 1) h

/-- Check every even `n` with `2 < n ≤ N`, counting down. -/
def checkFrom : Nat → Bool
  | 0 => true
  | n + 1 => (n + 1 ≤ 2 || (n + 1) % 2 != 0 || hasPart (n + 1)) && checkFrom n

def check (N : Nat) : Bool := checkFrom N

theorem check_sound (N : Nat) (h : check N = true) : UpTo N := by
  unfold check at h
  induction N with
  | zero => intro n h2 hn; omega
  | succ M ih =>
    unfold checkFrom at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hN, hM⟩ := h
    intro n h2 hn he
    by_cases hlt : n ≤ M
    · exact ih hM n h2 hlt he
    · have : n = M + 1 := by omega
      subst this
      simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hN
      rcases hN with (h' | h') | h'
      · omega
      · exact absurd he h'
      · exact hasPartFrom_sound _ _ _ h'

end Goldbach
