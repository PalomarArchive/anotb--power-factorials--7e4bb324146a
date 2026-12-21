module

public import ShiftPair.Radical
public import Mathlib.Algebra.Order.Ring.Cast
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section

/-! Gcd reduction and the two offsets in Appendix K §3. -/

namespace Hickerson.ShiftPair
noncomputable section
set_option autoImplicit false

open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

/-- A version for any two distinct positive integers up to n, valid already for H ≥ 27. -/
theorem integers_of_global (global : Global Shape.Local) {a b n : ℕ} {H : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) (han : a ≤ n) (hbn : b ≤ n)
    (hH : 27 ≤ H) (hn : log n ≤ H) :
    let g := a.gcd b
    47 / 100 * log (((a * b : ℕ) : ℝ) / (g : ℝ) ^ 2) ≤
      2 / 3 * H + 12 + 2 * log (|(a : ℝ) - b| / g) + 1304 / 1000 * log (radical (a * b)) := by
  intro g
  let U := a / g
  let V := b / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hgr : 0 < (g : ℝ) := by exact_mod_cast hg
  have hU : 0 < U := Nat.div_gcd_pos_of_pos_left b ha
  have hV : 0 < V := Nat.div_gcd_pos_of_pos_right a hb
  have cop : Nat.Coprime U V := Nat.coprime_div_gcd_div_gcd hg
  have hu : U * g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hv : V * g = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have huv : U ≠ V := by
    intro heq
    exact hne (by rw [← hu, ← hv, heq])
  have hd : U * V ∣ a * b := mul_dvd_mul ⟨g, hu.symm⟩ ⟨g, hv.symm⟩
  have hur : (U : ℝ) * g = a := by exact_mod_cast hu
  have hvr : (V : ℝ) * g = b := by exact_mod_cast hv
  have hprod : ((U * V : ℕ) : ℝ) = ((a * b : ℕ) : ℝ) / (g : ℝ) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hgr.ne'), Nat.cast_mul, Nat.cast_mul, ← hur, ← hvr]
    ring
  have hdiff : (((U : ℤ) - V).natAbs : ℝ) = |(a : ℝ) - b| / g := by
    rw [eq_div_iff hgr.ne', Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_natCast,
      Int.cast_natCast]
    calc
      |(U : ℝ) - V| * g = |(U : ℝ) - V| * |(g : ℝ)| := by rw [abs_of_pos hgr]
      _ = |(a : ℝ) - b| := by rw [← abs_mul, sub_mul, hur, hvr]
  rw [← hprod, ← hdiff]
  exact reduced_of_global global hU hV huv cop hd (Nat.mul_pos ha hb).ne'
    ((Nat.div_le_self a g).trans han) ((Nat.div_le_self b g).trans hbn) hH hn

private theorem window {n : ℕ} (hH : (1000000 : ℝ) ≤ log n) :
    (log n) ^ 4 < (n : ℝ) := by
  have hn : n ≠ 0 := by
    intro hz
    norm_num [hz] at hH
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hp : 0 < log n := by linarith only [hH]
  have h₁ := Real.pow_div_factorial_le_exp (log n) hp.le 5
  rw [Real.exp_log hn'] at h₁
  norm_num [Nat.factorial] at h₁
  have h₂ := mul_lt_mul_of_pos_right (show 120 < log n by linarith only [hH]) (pow_pos hp 4)
  linarith only [h₁, h₂]

theorem offset_lt {n i : ℕ} (hH : (1000000 : ℝ) ≤ log n)
    (hi : (i : ℝ) ≤ (log n) ^ 4) : i < n := by
  exact_mod_cast hi.trans_lt (window hH)

/-- Equation (5) with both offsets in the specified real window. -/
theorem offsets_of_global (global : Global Shape.Local) (n i j : ℕ)
    (hH : (1000000 : ℝ) ≤ log n)
    (hi : (i : ℝ) ≤ (log n) ^ 4) (hj : (j : ℝ) ≤ (log n) ^ 4) (hne : i ≠ j) :
    let a := n - i
    let b := n - j
    let g := a.gcd b
    47 / 100 * log (((a * b : ℕ) : ℝ) / (g : ℝ) ^ 2) ≤
      2 / 3 * log n + 12 + 2 * log (|(i : ℝ) - j| / g) +
        1304 / 1000 * log (radical (a * b)) := by
  have hi' := offset_lt hH hi
  have hj' := offset_lt hH hj
  have heq : |((n - i : ℕ) : ℝ) - ((n - j : ℕ) : ℝ)| = |(i : ℝ) - j| := by
    rw [Nat.cast_sub hi'.le, Nat.cast_sub hj'.le, show (n : ℝ) - i - (n - j) = j - (i : ℝ) by ring,
      abs_sub_comm]
  dsimp only
  rw [← heq]
  exact integers_of_global global (Nat.sub_pos_of_lt hi') (Nat.sub_pos_of_lt hj')
    (by omega) (Nat.sub_le n i) (Nat.sub_le n j) (by linarith only [hH]) le_rfl

end
end Hickerson.ShiftPair
