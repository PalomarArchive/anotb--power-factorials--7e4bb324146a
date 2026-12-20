module

public import Hickerson.SpectralScore
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
Local parameters and pointwise combination of the two orientations.
The arithmetic here handles the exceptional primes 2 and 3 separately.
-/

namespace Hickerson.PairEst

noncomputable section

def e (p : Nat.Primes) : ℝ := if p.val = 2 then 1 else 0

def b (p : Nat.Primes) : ℝ := if p.val = 3 then 1 else 0

def cut (p : Nat.Primes) : ℕ := if p.val = 2 ∨ p.val = 3 then 3 else 2

def D (p : Nat.Primes) (m : ℕ) : ℝ := (if m = 0 then 0 else 1) + e p

def depth (p : Nat.Primes) (k : ℕ) : ℝ := (k : ℝ) - e p - 3 / 2 * b p

/-- m is the order of T, k that of T−1. This is a lower bound on the mean
gain from the two square roots, for the orientation T. -/
def gain (p : Nat.Primes) (m k : ℕ) : ℝ :=
  if cut p ≤ k then b p / 2 + lowScore (depth p k)
  else -(b p / 2) + min 0 ((m : ℝ) / 6 - D p m)

theorem gain_zero {p : Nat.Primes} (hp : p.val ≠ 2) (hp' : p.val ≠ 3) :
    gain p 0 0 = 0 := by
  norm_num [gain, cut, D, e, b, hp, hp']

def tameLoss (p : Nat.Primes) (k : ℕ) : ℝ :=
  if 5 ≤ p.val then (loss k : ℝ) / 1000 else 0

private theorem combined_zero (p : Nat.Primes) (m : ℕ) :
    47 / 100 * (m : ℝ) - tameLoss p m - 4 * e p - 3 * b p ≤
      gain p m 0 + gain p 0 m := by
  by_cases hp2 : p.val = 2
  · by_cases hm : 3 ≤ m
    · have hm0 : m ≠ 0 := by omega
      have hr : (3 : ℝ) ≤ m := by exact_mod_cast hm
      have hw := wild_lower (c := (m : ℝ) - 1) (by linarith only [hr])
      norm_num [gain, cut, D, depth, tameLoss, e, b, hp2, hm, hm0]
      have hmin : -2 ≤ min 0 ((m : ℝ) / 6 - 2) := le_min (by norm_num) (by linarith only [hr])
      linarith only [hmin, hw]
    · have hm' : m ≤ 2 := by omega
      interval_cases m <;> norm_num [gain, cut, D, tameLoss, e, b, hp2, min_def]
  by_cases hp3 : p.val = 3
  · by_cases hm : 3 ≤ m
    · have hm0 : m ≠ 0 := by omega
      have hr : (3 : ℝ) ≤ m := by exact_mod_cast hm
      have hw := wild_lower (c := (m : ℝ) - 3 / 2) (by linarith only [hr])
      norm_num [gain, cut, D, depth, tameLoss, e, b, hp3, hm, hm0]
      have hmin : -1 ≤ min 0 ((m : ℝ) / 6 - 1) := le_min (by norm_num) (by linarith only [hr])
      linarith only [hmin, hw]
    · have hm' : m ≤ 2 := by omega
      interval_cases m <;> norm_num [gain, cut, D, tameLoss, e, b, hp3, min_def]
  have hp5 : 5 ≤ p.val := by
    have hp4 : p.val ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ p.property)
    have := p.property.two_le
    omega
  by_cases hm : 2 ≤ m
  · have hm0 : m ≠ 0 := by omega
    norm_num [gain, cut, D, depth, tameLoss, e, b, hp2, hp3, hp5, hm, hm0]
    linarith only [tame m hm]
  · have hm' : m ≤ 1 := by omega
    interval_cases m <;>
      norm_num [gain, cut, D, tameLoss, e, b, hp2, hp3, hp5, min_def, loss, rebates]

theorem combined (p : Nat.Primes) (m k : ℕ) (h : m = 0 ∨ k = 0) :
    47 / 100 * ((m + k : ℕ) : ℝ) - tameLoss p (m + k) - 4 * e p - 3 * b p ≤
      gain p m k + gain p k m := by
  rcases h with rfl | rfl
  · rw [Nat.zero_add, add_comm (gain p 0 k)]
    exact combined_zero p k
  · rw [Nat.add_zero]
    exact combined_zero p m

end

end Hickerson.PairEst
