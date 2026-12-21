module

public import ShiftSix.Base
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # The six-shift ratios and the archimedean estimate

For a root of ω² = −3 each embedding either fixes the two linear forms
or interchanges them. Complex conjugation interchanges them, so both
squared absolute values equal their product N.
-/

namespace Hickerson.Six

noncomputable section
set_option autoImplicit false

open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open scoped OAI.NumberTheory.Beal.Cyclic ComplexConjugate

private theorem ratio_avoids {z : ℕ} (hz : 30 < z) (ω : Qbar) (hw : ω ^ 2 = -3) :
    x z ω ≠ 0 ∧ x z ω ≠ 1 ∧ x z ω ≠ -1 := by
  have hN : (N z : Qbar) ≠ 0 := Nat.cast_ne_zero.mpr (by unfold N; omega)
  have hpq : P z ω ≠ 0 ∧ Q z ω ≠ 0 :=
    mul_ne_zero_iff.mp (by rw [norm_formula z ω hw]; exact hN)
  have hω : ω ≠ 0 := by rintro rfl; norm_num at hw
  have hF : (F z : Qbar) ≠ 0 := Nat.cast_ne_zero.mpr (F_pos hz).ne'
  have hd : P z ω ^ 6 ≠ Q z ω ^ 6 := by
    rw [← sub_ne_zero, difference hz ω hw]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hω) hF
  have hx : x z ω ^ 2 ≠ 1 := by
    rw [x, div_pow, ← pow_mul, ← pow_mul]
    exact fun h => hd ((div_eq_one_iff_eq (pow_ne_zero _ hpq.2)).mp h)
  refine ⟨div_ne_zero (pow_ne_zero _ hpq.1) (pow_ne_zero _ hpq.2), ?_, ?_⟩
  · exact fun h => hx (by simp [h])
  · exact fun h => hx (by simp [h])

private theorem ratio_map (z : ℕ) (ω : Qbar) (hw : ω ^ 2 = -3) (σ : Qbar →+* Qbar) :
    σ (x z ω) = x z ω ∨ σ (x z ω) = (x z ω)⁻¹ := by
  have h : (σ ω)^2 = ω^2 := by rw [← map_pow, hw]; simp [map_ofNat]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with hfix | hflip
  · left
    simp [x, P, Q, hfix, map_ofNat]
  · right
    simp [x, P, Q, hflip, map_ofNat, inv_div, sub_eq_add_neg]

/-- The signed ratios and their inverses are stable for any parameter w. -/
theorem envelope {z : ℕ} (hz : 30 < z) (ω : Qbar) (hw : ω ^ 2 = -3) (w : Qbar) :
    ∃ R : Finset Qbar, inverseStable w R ∧
      (∀ a ∈ R, a ≠ 0 ∧ a ≠ 1 ∧ a ≠ -1) ∧
      (∀ i : Bool, row z ω i / Q z ω ^ 3 ∈ R) ∧ R.card ≤ 4 := by
  classical
  let r := x z ω
  let R : Finset Qbar := {r, -r, r⁻¹, -(r⁻¹)}
  have mem {a : Qbar} : a ∈ R ↔ a = r ∨ a = -r ∨ a = r⁻¹ ∨ a = -(r⁻¹) := by
    simp only [R, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨R, ?_, ?_, ?_, Finset.card_le_four⟩
  · intro a ha σ
    have hσ : σ r = r ∨ σ r = r⁻¹ := ratio_map z ω hw σ
    have hs : σ a ∈ R ∧ (σ a)⁻¹ ∈ R := by
      rcases mem.mp ha with rfl | rfl | rfl | rfl <;>
        rcases hσ with h | h <;> simp [R, h]
    exact ⟨fun _ => hs.1, fun _ => hs.2⟩
  · intro a ha
    have hr : r ≠ 0 ∧ r ≠ 1 ∧ r ≠ -1 := ratio_avoids hz ω hw
    have hn : -r ≠ 0 ∧ -r ≠ 1 ∧ -r ≠ -1 :=
      ⟨neg_ne_zero.mpr hr.1, fun h => hr.2.2 (neg_eq_iff_eq_neg.mp h),
        fun h => hr.2.1 (neg_inj.mp h)⟩
    have inv_ok {t : Qbar} (h : t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) :
        t⁻¹ ≠ 0 ∧ t⁻¹ ≠ 1 ∧ t⁻¹ ≠ -1 := by
      simpa [inv_eq_iff_eq_inv] using h
    rcases mem.mp ha with rfl | rfl | rfl | rfl
    · exact hr
    · exact hn
    · exact inv_ok hr
    · rw [← inv_neg]
      exact inv_ok hn
  · intro i
    cases i <;> simp [R, r, row, x, neg_div]

private theorem conjugate_root {v : ℂ} (hv : v ^ 2 = -3) : conj v = -v := by
  have hs : (conj v)^2 = v^2 := by rw [← map_pow, hv]; simp [map_ofNat]
  apply (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_left
  intro he
  obtain ⟨u, rfl⟩ := Complex.conj_eq_iff_real.mp he
  have hu : u ^ 2 = (-3 : ℝ) := by exact_mod_cast hv
  linarith only [hu, sq_nonneg u]

private theorem cube_height (v : ℂ) :
    ‖v ^ 3‖ ^ ((2 : ℝ) / Shape.hex.n) = ‖v‖ ^ 2 := by
  rw [norm_pow, ← Real.rpow_natCast_mul (norm_nonneg _)]
  rw [show ((3 : ℕ) : ℝ) * (2 / Shape.hex.n) = ((2 : ℕ) : ℝ) by norm_num [Shape.n],
    Real.rpow_natCast]

/-- At infinity each of the two summands equals N, and z + 30 ≤ n suffices
for the stated height budget. -/
theorem infinity {z n : ℕ} (hz : 30 < z) (hn : z + 30 ≤ n)
    (ω : Qbar) (hw : ω ^ 2 = -3) (i : Bool) (σ : Qbar →+* ℂ) :
    Real.log (‖σ (row z ω i)‖ ^ ((2 : ℝ) / Shape.hex.n) +
      ‖σ (Q z ω ^ 3)‖ ^ ((2 : ℝ) / Shape.hex.n)) ≤
      2 * Real.log n + Real.log 16 := by
  have hω : (σ ω)^2 = -3 := by rw [← map_pow, hw]; simp [map_ofNat]
  have hc : conj (σ (P z ω)) = σ (Q z ω) := by
    simp [P, Q, conjugate_root hω, map_ofNat, sub_eq_add_neg]
  have he : ‖σ (P z ω)‖ = ‖σ (Q z ω)‖ := by rw [← hc, Complex.norm_conj]
  have hN : ‖σ (Q z ω)‖ ^ 2 = (N z : ℝ) := by
    rw [sq]
    have h := congrArg (fun a : Qbar => ‖σ a‖) (norm_formula z ω hw)
    simpa [norm_mul, he] using h
  have hr : ‖σ (row z ω i)‖ = ‖(σ (P z ω))^3‖ := by cases i <;> simp [row]
  have hbound : (N z : ℝ) ≤ 8 * (n : ℝ)^2 := by
    have hz' : (z : ℝ) + 30 ≤ (n : ℝ) := by exact_mod_cast hn
    have hsq := pow_le_pow_left₀ (by positivity) hz' 2
    unfold N
    push_cast
    linarith only [hsq, sq_nonneg (z : ℝ), Nat.cast_nonneg (α := ℝ) z]
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN₀ : 0 < (N z : ℝ) := Nat.cast_pos.mpr (by unfold N; omega)
  have hlog : 2 * Real.log n + Real.log 16 = Real.log ((n : ℝ)^2 * 16) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat]
  rw [hr, map_pow, cube_height, cube_height, he, hN, hlog]
  exact Real.log_le_log (by positivity) (by linarith only [hbound])


end
end Hickerson.Six
