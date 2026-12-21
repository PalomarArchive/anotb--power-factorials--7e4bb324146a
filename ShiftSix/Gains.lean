module

public import ShiftSix.Base

@[expose] public section

/-! # The two local gains for the six shifts

The contact order is obtained from the factored difference of the sixth
powers. The minimum term is added to the mean after evaluating the gains.
-/

namespace Hickerson.Six

noncomputable section
set_option autoImplicit false

open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open scoped OAI.NumberTheory.Beal.Cyclic
open Hickerson.ShiftBounds

private def v360 (p : Nat.Primes) : ℝ :=
  3 * e p + 2 * η p + (if p.val = 5 then 1 else 0)

private def contact (p : Nat.Primes) (z : ℕ) (a : ℝ) : ℝ :=
  v360 p + η p / 2 + ((F z).factorization p.val : ℝ) - 6 * a

private theorem prime_jet (p : Nat.Primes) {q : ℕ} (hq : q.Prime) :
    JExact (q : PadicAlgCl p.val) (if p.val = q then 1 else 0)
      ((if p.val = q then 1 else 0) - 1) := by
  apply ((JBound.natCast q).exact (VExact.prime hq)).mono
  split <;> norm_num

private theorem jet_360 (p : Nat.Primes) :
    JExact (360 : PadicAlgCl p.val) (v360 p) (v360 p - 1) := by
  have h := (((prime_jet p Nat.prime_two).pow_loss 3).mul_loss
    ((prime_jet p Nat.prime_three).pow_loss 2)).mul_loss
      (prime_jet p (show Nat.Prime 5 by decide))
  simp only [Nat.cast_ofNat] at h
  rw [show (2 : PadicAlgCl p.val) ^ 3 * 3 ^ 2 * 5 = 360 by norm_num] at h
  exact h

/-- Extracting the square root loses at most one, including at two. -/
private theorem omega_jet (p : Nat.Primes) {ω : PadicAlgCl p.val} (hw : ω ^ 2 = -3) :
    JExact ω (η p / 2) (η p / 2 - 1) := by
  have h3 : JExact (3 : PadicAlgCl p.val) (η p) 0 := by
    simpa only [Nat.cast_ofNat, η] using
      (JBound.natCast (p := p.val) 3).exact (VExact.prime Nat.prime_three)
  have hsq : JExact (ω ^ 2) (η p) (η p - η p) := by
    rw [hw, sub_self]
    exact h3.neg
  have ht : VExact p.val (2 : PadicAlgCl p.val) (e p) := VExact.two
  have h := hsq.of_pow (b := e p) (by simpa only [Nat.cast_ofNat] using ht)
  simp only [Nat.cast_ofNat] at h
  apply h.mono
  by_cases hp : p.val = 2
  · norm_num [η, e, hp]
  · norm_num [η, e, hp]
    split <;> norm_num

private theorem contact_jet (p : Nat.Primes) {z : ℕ} (hz : 30 < z)
    {ω : PadicAlgCl p.val} (hw : ω ^ 2 = -3) {a : ℝ}
    (hQ : JExact (Q z ω) a (a - 1)) :
    JExact (x z ω ^ 2 - 1) (contact p z a) (contact p z a - 1) := by
  have hF : JExact (F z : PadicAlgCl p.val) ((F z).factorization p.val : ℝ)
      (((F z).factorization p.val : ℝ) - 1) := by
    rw [Nat.factorization_def _ p.property]
    exact JExact.natCast (F_pos hz).ne'
  have h := (((jet_360 p).neg.mul_loss (omega_jet p hw)).mul_loss hF).div_loss
    (hQ.pow_loss 6)
  rw [x, div_pow, ← pow_mul, ← pow_mul, show 3 * 2 = 6 by decide,
    div_sub_one (pow_ne_zero _ hQ.val.ne), difference hz ω hw]
  simpa only [Nat.cast_ofNat, contact] using h

private theorem cube_min (p : Nat.Primes) {u v : PadicAlgCl p.val}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    Shape.hex.padMin (u ^ 3) (v ^ 3) = 2 * min (padVal u) (padVal v) := by
  rw [Shape.padMin, ((vExact_padVal hu).pow 3).padVal, ((vExact_padVal hv).pow 3).padVal]
  simp only [Shape.n, Nat.cast_ofNat]
  rcases le_total (padVal u) (padVal v) with h | h
  · rw [min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_left h (by norm_num))]
    ring
  · rw [min_eq_right h, min_eq_right (mul_le_mul_of_nonneg_left h (by norm_num))]
    ring

private theorem round_order {k : ℕ} {a : ℝ} (hi : ∃ r : ℕ, 6 * a = (r : ℝ))
    (hk : (k : ℝ) < 6 * a) : (k : ℝ) + 1 ≤ 6 * a := by
  obtain ⟨r, hr⟩ := hi
  rw [hr] at hk ⊢
  have h : k < r := by exact_mod_cast hk
  exact_mod_cast Nat.succ_le_of_lt h

/-- Compare the two possible local choices with the uniform deficit.
At three, integrality of six times the common valuation is essential. -/
private theorem compare_gain (p : Nat.Primes) (z : ℕ) {a : ℝ}
    (ha : 0 ≤ a) (hc : 2 * a ≤ cap p) (hi : ∃ r : ℕ, 6 * a = (r : ℝ)) :
    (1 ≤ contact p z a - e p - 3 / 2 * η p →
      gain z p ≤ 2 * a + η p / 2 +
        47 / 100 * (contact p z a - e p - 3 / 2 * η p - 1)) ∧
    (contact p z a - e p - 3 / 2 * η p < 1 → gain z p ≤ 2 * a - η p / 2) := by
  by_cases h2 : p.val = 2
  · norm_num [gain, cap, contact, v360, penalty, e, η, h2] at hc ⊢
    constructor <;> intro h <;> linarith only [hc, h]
  by_cases h3 : p.val = 3
  · norm_num [gain, cap, contact, v360, penalty, e, η, h3] at hc ⊢
    constructor
    · intro h
      linarith only [hc, h]
    · intro h
      have hr := round_order (k := (F z).factorization 3) hi (by linarith only [h])
      linarith only [hc, hr]
  by_cases h5 : p.val = 5
  · norm_num [gain, cap, contact, v360, penalty, e, η, h5] at hc ⊢
    constructor <;> intro h <;> linarith only [hc, h]
  have hp7 : 7 ≤ p.val := by
    have h := p.property
    have h4 : p.val ≠ 4 := by intro h'; rw [h'] at h; exact (by decide : ¬ Nat.Prime 4) h
    have h6 : p.val ≠ 6 := by intro h'; rw [h'] at h; exact (by decide : ¬ Nat.Prime 6) h
    have := h.two_le
    omega
  by_cases hd : p.val ∣ F z
  · norm_num [gain, cap, contact, v360, penalty, e, η, h2, h3, h5, hp7, hd] at hc ⊢
    constructor <;> intro h <;> linarith only [hc, ha, h]
  · norm_num [gain, cap, contact, v360, penalty, e, η, h2, h3, h5, hd,
      Nat.factorization_eq_zero_of_not_dvd hd] at hc ⊢
    constructor <;> intro h <;> linarith only [hc, ha, h]

private theorem unit_local (p : Nat.Primes) {u : PadicAlgCl p.val} (h : JExact u 0 0) :
    Shape.hex.Local p (7 / 2) u (-(η p / 2)) := by
  refine Shape.Local.inactive (D := 0) (m := 0) (by simpa only [sub_zero] using h)
    le_rfl ?_
  simp only [show Shape.hex.vd p.val = η p / 2 from rfl,
    show Shape.hex.wild p.val = η p from rfl, abs_zero, zero_div]
  exact le_min le_rfl (by linarith)

private theorem nonunit_local (p : Nat.Primes) (hp : 7 ≤ p.val)
    {u : PadicAlgCl p.val} {s : ℝ} (hs : 3 ≤ |s|) (h : JExact u s (s - 1)) :
    Shape.hex.Local p (7 / 2) u 0 := by
  refine Shape.Local.inactive h (by norm_num) ?_
  have h3 : p.val ≠ 3 := by omega
  norm_num [Shape.vd, Shape.wild, Shape.n, h3]
  linarith only [hs]

/-- The two simultaneous local gains and the common minimum bound, Appendix J §4. -/
theorem gains (p : Nat.Primes) {z : ℕ} (hz : 30 < z)
    (ω : PadicAlgCl p.val) (hw : ω ^ 2 = -3)
    (data : EqualData p z ω ∨ (7 ≤ p.val ∧ UnequalData p z ω)) :
    ∃ a b : ℝ, Shape.hex.Local p (7 / 2) (x z ω) a ∧
      Shape.hex.Local p (7 / 2) (-(x z ω)) b ∧
      Shape.hex.padMin (P z ω ^ 3) (Q z ω ^ 3) ≤ cap p ∧
      2 * gain z p ≤ a + b + 2 * Shape.hex.padMin (P z ω ^ 3) (Q z ω ^ 3) := by
  rcases data with ⟨t, ht, hcap, hi, hP, hQ, hx⟩ |
    ⟨hp, hf, hmin, hP, hQ, s, hs, hx⟩
  · rw [cube_min p hP.val.ne hQ.val.ne, hP.padVal, hQ.padVal, min_self]
    obtain ⟨ha, hb⟩ := compare_gain p z ht hcap hi
    rcases le_or_gt 1 (contact p z t - e p - 3 / 2 * η p) with hc | hc
    · obtain ⟨a, b, h₁, h₂, hab⟩ := six_shift p (contact_jet p hz hw hQ) hc
      exact ⟨a, b, h₁, h₂, hcap, by linarith only [hab, ha hc, hc]⟩
    · exact ⟨_, _, unit_local p hx, unit_local p hx.neg, hcap, by linarith only [hb hc]⟩
  · rw [cube_min p hP hQ, hmin]
    refine ⟨0, 0, nonunit_local p hp hs hx, nonunit_local p hp hs hx.neg, ?_, ?_⟩
    · norm_num [cap, show p.val ≠ 2 by omega, show p.val ≠ 3 by omega, show p.val ≠ 5 by omega]
    · norm_num [gain, penalty, hf, show p.val ≠ 2 by omega, show p.val ≠ 3 by omega,
        show p.val ≠ 5 by omega]
      split <;> norm_num

end

end Hickerson.Six
