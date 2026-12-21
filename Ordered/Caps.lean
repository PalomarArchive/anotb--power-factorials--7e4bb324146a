module

public import Ordered.Scale
public import Ordered.Endpoints

@[expose] public section

/-! # Uniform bounds even for small residual arguments -/

noncomputable section
open Real Finset Power373 Power373.TailLog
namespace Ordered

variable {R P : ℕ} {b : ℝ}

theorem Scale.factorial_cost (h : Scale R P b) {u : ℕ} (hu : 2 ≤ u) (huR : u ≤ R) :
    (u:ℝ)/40 ≤ charge R P u.factorial :=
  residual_lower h.hr h.hp h.hlog h.hgap h.hlam h.hlim (prime_count h.hp)
    (fun _ h₁ h₂ => paid_fac h₁ h.hp h₂) hu huR

/-- At scale R, the same weight is bounded above on every factorial.
This follows directly from the u-th term of the exponential series. -/
theorem Scale.factorial_cap (h : Scale R P b) (u : ℕ) :
    charge R P u.factorial ≤ R := by
  have hr := h.hr
  have hR : 0 < (R:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun e => by norm_num [e] at hr)
  have hL : 0 < log R := by linarith
  have hpos : 0 ≤ lam R P := by linarith [h.hlam]
  have hlt : lam R P ≤ 1 := by linarith [h.hlim]
  have normalized : rate (P+1) = lam R P * log R := by
    rw [lam,div_mul_cancel₀ _ hL.ne']
  have hf : (0:ℝ) < u.factorial := Nat.cast_pos.mpr u.factorial_pos
  have lower := Real.log_le_log (by positivity) (Real.pow_div_factorial_le_exp R hR.le u)
  rw [Real.log_div (by positivity) hf.ne', Real.log_pow, Real.log_exp] at lower
  have fit : paid (P+1) u.factorial ≤ (u:ℝ)*rate (P+1) := by
    rw [rate,paid,mul_sum]
    apply sum_le_sum
    intro p hp
    have prime := (small_mem.mp hp).2
    rw [← mul_div_assoc, mul_comm (u:ℝ) (log p), mul_div_assoc, mul_comm (log p)]
    exact mul_le_mul_of_nonneg_right (v_fac_upper prime u) (prime_log_pos prime).le
  rw [normalized] at fit
  unfold charge
  calc
    _ ≤ lam R P * ((u:ℝ)*log R - log u.factorial) := by linarith
    _ ≤ lam R P * R := mul_le_mul_of_nonneg_left lower hpos
    _ ≤ (R:ℝ) := mul_le_of_le_one_left hR.le hlt

end Ordered
