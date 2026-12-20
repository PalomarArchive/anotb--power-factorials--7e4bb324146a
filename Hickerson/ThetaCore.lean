module

public import Hickerson.Basic
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace Hickerson

open Finset

theorem T_mono : Monotone T := by
  intro x y h
  apply sum_le_sum_of_subset_of_nonneg
  · exact filter_subset_filter _ (range_mono (Nat.succ_le_succ h))
  · exact fun _ _ _ => Nat.zero_le _

theorem T_zero : T 0 = 0 := by
  simp [T]

theorem T_succ (x : ℕ) : T (x+1) =
    T x + if 5 ≤ x+1 ∧ (x+1).Prime then wt (x+1) else 0 := by
  simp only [T, sum_filter, sum_range_succ]

namespace Theta

/- The test below is exact through 2^16. A non-prime x ≥ 5 has a prime
   factor ≤ 256 and strictly below x. A prime is coprime to all integers
   from 1 through min (x-1) 256. -/
def testPrime (x : ℕ) : Bool :=
  (5 ≤ x) && (Nat.gcd x (if x ≤ 256 then (x-1).factorial else (256 : ℕ).factorial) == 1)

theorem testPrime_iff {x : ℕ} (hx : x ≤ 65536) :
    testPrime x = true ↔ 5 ≤ x ∧ x.Prime := by
  simp only [testPrime, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine and_congr_right fun h => ?_
  split
  · change x.Coprime (x-1).factorial ↔ x.Prime
    rw [Nat.coprime_factorial_iff (by omega)]
    refine ⟨fun a => ?_, fun hp => by rw [hp.minFac_eq]; omega⟩
    by_contra np
    have h' := (Nat.not_prime_iff_minFac_lt (by omega : 2 ≤ x)).mp np
    omega
  · change x.Coprime (256 : ℕ).factorial ↔ x.Prime
    rw [Nat.coprime_factorial_iff (by omega)]
    refine ⟨fun a => ?_, fun hp => by rw [hp.minFac_eq]; omega⟩
    by_contra np
    have hs := Nat.minFac_sq_le_self (by omega : 0 < x) np
    have : 66049 ≤ x := Nat.le_trans (Nat.pow_le_pow_left (by omega : 257 ≤ x.minFac) 2) hs
    omega

/-- Each entry is checked relative to its predecessor. Powers are compared
    directly to certify the bit length without recursively computing a log. -/
def validStep (tab : ℕ → ℕ) (i : ℕ) : Bool :=
  if testPrime (i+1) then
    let w := tab (i+1) - tab i
    let x := (i+1)^256
    (0 < w) && (2^(w-1) ≤ x) && (x < 2^w)
  else tab (i+1) == tab i

theorem validStep_sound {tab : ℕ → ℕ} {i : ℕ} (hi : i < 65536)
    (h : validStep tab i = true) (he : T i = tab i) : T (i+1) = tab (i+1) := by
  rw [T_succ, he]
  simp only [validStep, testPrime_iff hi] at h
  split
  next hprime =>
    rw [ite_eq_left hprime] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hp : (i + 1) ^ 256 ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (Nat.succ_pos _))
    have heq : Nat.log2 ((i+1)^256) = tab (i+1) - tab i - 1 :=
      (Nat.log2_eq_iff hp).mpr ⟨h.1.2, by rw [Nat.sub_add_cancel h.1.1]; exact h.2⟩
    rw [wt, heq]
    omega
  next hprime =>
    rw [ite_eq_right hprime, beq_iff_eq] at h
    exact (Nat.add_zero _).trans h.symm

def check (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => check f k && f k

theorem check_sound {f : ℕ → Bool} {k : ℕ} (h : check f k = true) :
    ∀ i < k, f i = true := by
  induction k with
  | zero => exact fun _ hi => absurd hi (Nat.not_lt_zero _)
  | succ k ih =>
    rw [check, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hlt
    · exact h.2
    · exact ih h.1 _ hlt

def checkTable (tab : ℕ → ℕ) (blocks : ℕ) : Bool :=
  check (fun b => check (fun j => validStep tab (b*256 + j)) 256) blocks

theorem checkTable_sound {tab : ℕ → ℕ} {blocks : ℕ} (hb : blocks ≤ 256)
    (h0 : tab 0 = 0) (h : checkTable tab blocks = true) (x : ℕ)
    (hx : x ≤ blocks*256) : T x = tab x := by
  induction x with
  | zero => exact T_zero.trans h0.symm
  | succ i ih =>
    apply validStep_sound (by omega) _ (ih (by omega))
    have hv : validStep tab (i / 256 * 256 + i % 256) = true :=
      check_sound (check_sound h (i / 256) (by omega)) (i % 256) (by omega)
    rwa [Nat.div_add_mod' i 256] at hv

end Theta
end Hickerson
