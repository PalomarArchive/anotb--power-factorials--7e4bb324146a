module

public import Hickerson.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace Hickerson

set_option exponentiation.threshold 370

/-- The weight uses units of 1/256 bit. The loss of 370 units absorbs one nat
of logarithm per factor since 370 log 2 > 256. -/
theorem transfer_log_fact (a : ℕ) (ha : 128 ≤ a) :
    ((a * (wt a - 1 - 370) : ℕ) : ℝ) * Real.log 2 ≤ 256 * Real.log (a.factorial : ℝ) := by
  have ha₀ : 0 < a := by omega
  have hr : 0 < (a : ℝ) := by exact_mod_cast ha₀
  have hf : 0 < (a.factorial : ℝ) := by exact_mod_cast a.factorial_pos
  have hfac := Real.log_le_log (by positivity) (Real.pow_div_factorial_le_exp a hr.le a)
  rw [Real.log_div (by positivity) hf.ne', Real.log_pow, Real.log_exp] at hfac
  let k := Nat.log 2 (a ^ 256)
  have hlo : (2 : ℝ) ^ k ≤ (a : ℝ) ^ 256 := by
    exact_mod_cast Nat.pow_log_le_self 2 (pow_ne_zero 256 ha₀.ne')
  have hlog := Real.log_le_log (by positivity) hlo
  rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at hlog
  have hk : 370 ≤ k :=
    Nat.le_log_of_pow_le (by decide) ((by decide : 2^370 ≤ (128 : ℕ)^256).trans
      (Nat.pow_le_pow_left ha 256))
  have hweight : (((wt a - 1 - 370 : ℕ) : ℝ)) = (k : ℝ) - 370 := by
    rw [wt, Nat.add_sub_cancel, Nat.log2_eq_log_two, Nat.cast_sub hk, Nat.cast_ofNat]
  have hklog : ((k : ℝ) - 370) * Real.log 2 ≤ 256 * Real.log (a : ℝ) - 256 := by
    linarith only [hlog, Real.log_two_gt_d9]
  rw [Nat.cast_mul, hweight, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hklog hr.le).trans (by linarith only [hfac])

end Hickerson
