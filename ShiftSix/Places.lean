module

public import ShiftSix.Gains
public import ShiftSix.Tame
public import ShiftSix.Three
public import ShiftSix.TwoFive
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! # All finite places for the two cubic rows -/

namespace Hickerson.Six

noncomputable section
set_option autoImplicit false

open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open scoped OAI.NumberTheory.Beal.Cyclic

theorem local_data (p : Nat.Primes) {z : ℕ} (hz : 30 < z) (ω : PadicAlgCl p.val)
    (hw : ω ^ 2 = -3) : EqualData p z ω ∨ (7 ≤ p.val ∧ UnequalData p z ω) := by
  rcases le_or_gt 7 p.val with hp | hp
  · exact (tame p hp hz ω hw).imp_right (And.intro hp)
  have cases : p.val = 2 ∨ p.val = 3 ∨ p.val = 5 := by
    have aux (t : ℕ) (prime : t.Prime) (lt : t < 7) : t = 2 ∨ t = 3 ∨ t = 5 := by
      have lo := prime.two_le
      interval_cases t <;> first | decide | exact False.elim (by revert prime; decide)
    exact aux p.val p.property hp
  left
  rcases cases with h | h | h
  · exact two_five p (Or.inl h) hz ω hw
  · exact three p h hz ω hw
  · exact two_five p (Or.inr h) hz ω hw

/-- Combine both signs, keeping the nonzero minimum at each small prime. -/
theorem places {z : ℕ} (hz : 30 < z) (ω : Qbar) (hw : ω ^ 2 = -3)
    (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val) :
    ∃ d : Bool → ℝ,
      (∀ i, Shape.hex.Local p (7/2) (σ (row z ω i) / σ (Q z ω ^ 3)) (d i) ∧
        Shape.hex.padMin (σ (row z ω i)) (σ (Q z ω ^ 3)) ≤ cap p) ∧
      Fintype.card Bool * gain z p ≤
        ∑ i, (d i + Shape.hex.padMin (σ (row z ω i)) (σ (Q z ω ^ 3))) := by
  have hσ : (σ ω)^2 = -3 := by rw [← map_pow, hw]; simp [map_ofNat]
  obtain ⟨a,b,ha,hb,hcap,hs⟩ := gains p hz (σ ω) hσ (local_data p hz (σ ω) hσ)
  have hp : σ (P z ω) = P z (σ ω) := by simp [P, map_ofNat]
  have hq : σ (Q z ω) = Q z (σ ω) := by simp [Q, map_ofNat]
  have hm (i : Bool) : Shape.hex.padMin (σ (row z ω i)) (σ (Q z ω ^ 3)) =
      Shape.hex.padMin (P z (σ ω) ^ 3) (Q z (σ ω) ^ 3) := by
    cases i <;> simp [row, hp, hq, Shape.padMin, padVal]
  refine ⟨fun i => bif i then a else b, fun i => ⟨?_, (hm i).le.trans hcap⟩, ?_⟩
  · cases i
    · simpa [row, hp, hq, x, neg_div] using hb
    · simpa [row, hp, hq, x] using ha
  · simp only [hm, Fintype.card_bool, Nat.cast_ofNat, Fintype.sum_bool, Bool.cond_true, Bool.cond_false]
    linarith only [hs]

end

end Hickerson.Six
