module

public import ShiftPair.Anomaly

@[expose] public section

/-!
The exceptional-prime consequence in Appendix K §3.
Only the two explicit inequalities from §2 are used as hypotheses.
-/

namespace Hickerson.ShiftPair
noncomputable section
set_option autoImplicit false

open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

/-- The comparison value β of equation (6), with H = log n. -/
def beta (n Q : ℕ) : ℝ :=
  min (896 / 1000) (1796 / 1000 - 679 / 1000 * ((Q : ℝ) / log n))

/-- Equation (2) at the prime 2, written as an attained lower bound. -/
def BinaryPeak (n Q : ℕ) : Prop :=
  ∃ i : ℕ, i < 5000 ∧ 98 / 100 * (Q : ℝ) - 5000 < (padicValNat 2 (n - i) : ℝ)

private theorem log_two_lower : 693 / 1000 ≤ log 2 := by beal_num

theorem alpha_two_lower {n Q : ℕ} (hH : (1000000 : ℝ) ≤ log n) (h₂ : BinaryPeak n Q) :
    679 / 1000 * ((Q : ℝ) / log n) - 5 / 1000 < alpha n 2 := by
  obtain ⟨i, hi, hv⟩ := h₂
  have hi' : (i : ℝ) ≤ (log n) ^ 4 := by
    have h : (i : ℝ) ≤ 5000 := by exact_mod_cast hi.le
    exact h.trans ((show (5000 : ℝ) ≤ 1000000 ^ 4 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) hH 4))
  have hpos : 0 < log n := by linarith only [hH]
  have hs := mul_le_mul_of_nonneg_left log_two_lower
    (Nat.cast_nonneg (α := ℝ) (padicValNat 2 (n - i)))
  refine lt_of_lt_of_le ?_ (le_alpha 2 hi')
  rw [← mul_div_assoc, sub_lt_iff_lt_add, div_lt_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne']
  linarith only [hH, hv, hs, Nat.cast_nonneg (α := ℝ) Q]

theorem beta_bounds {n Q : ℕ} (hH : (1000000 : ℝ) ≤ log n)
    (hQ : (Q : ℝ) - 1 < 3 / 2 * log n) :
    77 / 100 < beta n Q ∧ (Q : ℝ) / log n * beta n Q < 1188 / 1000 := by
  have hpos : 0 < log n := by linarith only [hH]
  have hq : (Q : ℝ) / log n < 1501 / 1000 :=
    (div_lt_iff₀ hpos).mpr (by linarith only [hH, hQ])
  have hq0 : 0 ≤ (Q : ℝ) / log n := by positivity
  unfold beta
  constructor
  · exact lt_min (by norm_num) (by linarith only [hq])
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_right _ _) hq0) ?_
    linarith only [sq_nonneg ((1796 : ℝ) / 1000 - 2 * (679 / 1000) * ((Q : ℝ) / log n))]

private theorem exceptional_large (global : Global Shape.Local) {n Q p : ℕ}
    (hH : (1000000 : ℝ) ≤ log n) (h₂ : BinaryPeak n Q)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp' : (p : ℝ) ≤ 2 * log n)
    (hbad : beta n Q < alpha n p) : 896 / 1000 < alpha n p := by
  have htwo : ((2 : ℕ) : ℝ) ≤ 2 * log n := by
    rw [Nat.cast_ofNat]
    linarith only [hH]
  have h := alpha_pair_of_global global hH hp Nat.prime_two hp2 hp' htwo
  have bound : alpha n p ≤ 1796 / 1000 - 679 / 1000 * ((Q : ℝ) / log n) :=
    by linarith only [h, alpha_two_lower hH h₂]
  by_contra! hsmall
  exact hbad.not_ge (le_min hsmall bound)

theorem exceptional_of_global (global : Global Shape.Local) {n Q : ℕ}
    (hH : (1000000 : ℝ) ≤ log n) (h₂ : BinaryPeak n Q) :
    Set.Subsingleton {p : ℕ | p.Prime ∧ p ≠ 2 ∧ (p : ℝ) ≤ 2 * log n ∧ beta n Q < alpha n p} := by
  rintro p ⟨hp, hp2, hp', hpbad⟩ q ⟨hq, hq2, hq', hqbad⟩
  by_contra hpq
  have h := alpha_pair_of_global global hH hp hq hpq hp' hq'
  linarith only [h, exceptional_large global hH h₂ hp hp2 hp' hpbad,
    exceptional_large global hH h₂ hq hq2 hq' hqbad]

end
end Hickerson.ShiftPair
