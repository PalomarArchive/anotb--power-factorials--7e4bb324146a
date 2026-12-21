module

public import ShiftSix.Base

@[expose] public section

/-! # The ramified prime 3 in Appendix J

The two terms of each linear form have integral and strictly half-integral
valuations, so they cannot cancel. Cubing a unit recovers one full unit of
jet loss at 3.
-/

namespace Hickerson.Six
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.Beal
open scoped OAI.NumberTheory.Beal.Cyclic

private theorem three_root (p : Nat.Primes) (hp : p.val = 3)
    {ω : PadicAlgCl p.val} (hw : ω ^ 2 = -3) :
    JExact ω (1 / 2) (1 / 2 - 1) := by
  have h3 := (JExact.self (p := p.val)).neg
  have hp' : (p.val : PadicAlgCl p.val) = 3 := by exact_mod_cast hp
  rw [hp', ← hw] at h3
  have h2 := VExact.prime (p := p.val) Nat.prime_two
  rw [ite_eq_right (show p.val ≠ 2 by omega)] at h2
  simpa only [Nat.cast_ofNat, sub_zero] using h3.of_pow h2

/-- The linear proxy for the cube is 3 y² D(y). Its error has valuation
at least zero for a unit, and the factor 3 offsets the loss in D(y). -/
private theorem three_cube (p : Nat.Primes) (hp : p.val = 3)
    {y : PadicAlgCl p.val} (hy : JExact y 0 (0 - 1)) :
    JExact (y ^ 3) 0 0 := by
  refine ⟨by simpa only [mul_zero] using hy.val.pow 3, fun j => ?_⟩
  have hc := (j.proxy hy.val.bound).pow 3
  rw [mul_zero] at hc
  have h3 := (VExact.prime (p := p.val) Nat.prime_three).coe
  rw [ite_eq_left hp, PadicComplex.coe_eq, map_natCast] at h3
  apply (hc.der_iff le_rfl).mpr
  exact ((h3.bound.mul (hy.val.coe.pow (3 - 1)).bound).mul (hy.der j)).mono (by norm_num)

private theorem three_small {p z : ℕ} (hp : p = 3) :
    padicValNat p (2 * z + 30) ≤ 1 ∨ padicValNat p z ≤ 1 := by
  subst p
  by_contra! h
  have h₁ : 3 ^ 2 ∣ 2 * z + 30 := (pow_dvd_pow 3 h.1).trans pow_padicValNat_dvd
  have h₂ : 3 ^ 2 ∣ z := (pow_dvd_pow 3 h.2).trans pow_padicValNat_dvd
  norm_num at h₁ h₂
  omega

theorem three (p : Nat.Primes) (hp : p.val = 3) {z : ℕ} (hz : 30 < z)
    (ω : PadicAlgCl p.val) (hw : ω ^ 2 = -3) : EqualData p z ω := by
  let t := padicValNat p.val (2 * z + 30)
  let u := padicValNat p.val z
  let a := min (t : ℝ) (1 / 2 + (u : ℝ))
  have ht := JExact.natCast (p := p.val) (show 2 * z + 30 ≠ 0 by omega)
  have hu := (three_root p hp hw).mul_loss
    (JExact.natCast (p := p.val) (show z ≠ 0 by omega))
  have hne : (t : ℝ) ≠ 1 / 2 + (u : ℝ) := by
    rcases le_or_gt t u with h | h
    · have h' : (t : ℝ) ≤ u := by exact_mod_cast h
      linarith only [h']
    · have h' : (u : ℝ) + 1 ≤ t := by exact_mod_cast Nat.succ_le_of_lt h
      linarith only [h']
  have hP : JExact (P z ω) a (a - 1) := by
    simpa only [P, a, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, min_sub_sub_right] using
      ht.add_of_ne hu hne
  have hQ : JExact (Q z ω) a (a - 1) := by
    simpa only [Q, a, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, min_sub_sub_right] using
      ht.sub_of_ne hu hne
  refine ⟨a, le_min (by positivity) (by positivity), ?_, ?_, hP, hQ, ?_⟩
  · have hc : cap p = 3 := by norm_num [cap, hp]
    rw [hc]
    rcases three_small (z := z) hp with h | h
    · have ht' : (t : ℝ) ≤ 1 := by exact_mod_cast h
      have ha : a ≤ t := min_le_left _ _
      linarith only [ha, ht']
    · have hu' : (u : ℝ) ≤ 1 := by exact_mod_cast h
      have ha : a ≤ 1 / 2 + (u : ℝ) := min_le_right _ _
      linarith only [ha, hu']
  · unfold a
    rcases min_choice (t : ℝ) (1 / 2 + (u : ℝ)) with h | h
    · exact ⟨6 * t, by rw [h]; push_cast; ring⟩
    · exact ⟨3 + 6 * u, by rw [h]; push_cast; ring⟩
  · rw [x, ← div_pow]
    have hy := hP.div_loss hQ
    rw [sub_self] at hy
    exact three_cube p hp hy

end
end Hickerson.Six
