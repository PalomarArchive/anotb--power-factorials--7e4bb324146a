module

public import Ordered.Base
public import Ordered.Factors

@[expose] public section

/-! # The cutoff for the small-prime comparison -/

noncomputable section
open Real Finset Power373 Power373.TailLog
namespace Ordered

def exponent (b : ℝ) : ℝ := 1 - 1 / (2*b)

theorem exponent_range {b : ℝ} (hb : 1 ≤ b) (hb' : b ≤ 2) :
    1/2 ≤ exponent b ∧ exponent b ≤ 3/4 := by
  have pos : 0 < 2*b := by linarith
  have h₁ : 1/(2*b) ≤ 1/2 := (div_le_iff₀ pos).mpr (by linarith)
  have h₂ : 1/4 ≤ 1/(2*b) := (le_div_iff₀ pos).mpr (by linarith)
  unfold exponent
  constructor <;> linarith

structure Scale (R P : ℕ) (b : ℝ) : Prop where
  hb : 1 ≤ b
  hb' : b ≤ 2
  hr : 1024 ≤ log R
  hp : 2 ≤ P
  hlog : log R/2 ≤ log P
  hgap : log P ≤ 3/4*log R + 3
  hlam : 1/2 ≤ lam R P
  hlim : lam R P ≤ 7/8
  alpha : exponent b ≤ lam R P
  size : (P:ℝ) ≤ 2 * exp 2 * (R:ℝ)^exponent b
  large : log R ≤ P

theorem choose_scale {R : ℕ} {b : ℝ} (hb : 1 ≤ b) (hb' : b ≤ 2)
    (hr : 1024 ≤ log R) : ∃ P : ℕ, Scale R P b := by
  have hR : 0 < (R:ℝ) := by
    by_contra! h
    have he : (R:ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [he, log_zero] at hr
    norm_num at hr
  let L : ℝ := log R
  let a := exponent b
  let x := a*L + 2
  let P := ⌈exp x⌉₊
  have ha : 1/2 ≤ a ∧ a ≤ 3/4 := exponent_range hb hb'
  have hL : 1024 ≤ L := hr
  have hpL : 0 < L := by linarith
  have h₁ := mul_le_mul_of_nonneg_right ha.1 hpL.le
  have h₂ := mul_le_mul_of_nonneg_right ha.2 hpL.le
  have hx : L/2+2 ≤ x := by unfold x; linarith
  have hxp : 2 ≤ x := by linarith
  have hP : exp x ≤ (P:ℝ) := Nat.le_ceil _
  have hp : 2 ≤ P := by
    have : (2:ℝ) ≤ P := by linarith [Real.add_one_le_exp x]
    exact_mod_cast this
  have hp' : 0 < (P:ℝ) := lt_of_lt_of_le (exp_pos _) hP
  have upper : (P:ℝ) ≤ 2 * exp x := by
    have h : (P:ℝ) < exp x + 1 := Nat.ceil_lt_add_one (exp_pos x).le
    linarith [Real.add_one_le_exp x]
  have below : x ≤ log P := (Real.le_log_iff_exp_le hp').mpr hP
  have above : log P ≤ x+1 := by
    apply (Real.log_le_iff_le_exp hp').mpr
    rw [exp_add,mul_comm (exp x)]
    exact upper.trans (mul_le_mul_of_nonneg_right exp_one_gt_two.le (exp_pos _).le)
  have hlog : L/2 ≤ log P := by linarith
  have hgap : log P ≤ 3/4*L + 3 := by unfold x at above; linarith
  obtain ⟨lo,hi⟩ := rate_bounds hp
  have hα : exponent b ≤ lam R P := by
    change a ≤ rate (P+1) / L
    apply (le_div_iff₀ hpL).mpr
    unfold x at below
    linarith
  refine ⟨P,hb,hb',hr,hp,hlog,hgap,ha.1.trans hα,?_,hα,?_,?_⟩
  · change rate (P+1)/L ≤ 7/8
    exact (div_le_iff₀ hpL).mpr (by linarith)
  · refine upper.trans_eq ?_
    rw [Real.rpow_def_of_pos hR]
    unfold x a L
    rw [Real.exp_add,mul_comm (exponent b)]
    ring
  · have step := Real.add_one_le_exp (x/2)
    have h₃ : (x/2+1)^2 ≤ exp x := by
      calc
        _ ≤ (exp (x/2))^2 := pow_le_pow_left₀ (by linarith) step 2
        _ = exp x := by rw [sq, ← Real.exp_add]; congr 1; ring
    change L ≤ (P:ℝ)
    nlinarith [sq_nonneg (x/2-1)]

end Ordered
