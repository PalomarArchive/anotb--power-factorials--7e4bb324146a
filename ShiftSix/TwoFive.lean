module

public import ShiftSix.Base
public import Mathlib.Data.Nat.ModEq

@[expose] public section

/-! # The two inert primes in the six-shift estimate

Use the Eisenstein basis 1, w with w = (ω - 1) / 2. The common integral
factor d = gcd(z+30, 2z) divides 60. After cancellation the two factors
have norm A²+AB+B² for coprime A and B. This is a unit at both 2 and 5.
-/

namespace Hickerson.Six

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.Beal
open scoped OAI.NumberTheory.Beal.Cyclic

private theorem tf_norm_not_dvd {q : ℕ} (hq : q = 2 ∨ q = 5)
    {A B : ℕ} (hc : Nat.Coprime A B) :
    ¬ q ∣ A^2 + A*B + B^2 := by
  have hres : ∀ a b : Fin q, q ∣ a.val^2 + a.val*b.val + b.val^2 →
      a.val = 0 ∧ b.val = 0 := by
    rcases hq with rfl | rfl <;> decide
  intro h
  have hA := Nat.mod_modEq A q
  have hB := Nat.mod_modEq B q
  have hm := ((hA.pow 2).add (hA.mul hB)).add (hB.pow 2)
  have hpos : 0 < q := by omega
  obtain ⟨ha, hb⟩ := hres ⟨A % q, Nat.mod_lt A hpos⟩ ⟨B % q, Nat.mod_lt B hpos⟩
    ((hm.dvd_iff (dvd_refl q)).mpr h)
  exact Nat.not_coprime_of_dvd_of_dvd (show 1 < q by omega)
    (Nat.dvd_iff_mod_eq_zero.mpr ha) (Nat.dvd_iff_mod_eq_zero.mpr hb) hc

private theorem tf_cap (p : Nat.Primes) (hp : p.val = 2 ∨ p.val = 5)
    {d : ℕ} (hd : d ∣ 60) :
    2 * (padicValNat p.val d : ℝ) ≤ cap p := by
  have hpow : p.val ^ padicValNat p.val d ∣ 60 := pow_padicValNat_dvd.trans hd
  rcases hp with hp | hp
  · rw [hp] at hpow
    have hle : padicValNat 2 d ≤ 2 := by
      by_contra h
      exact (by decide : ¬ (2 : ℕ)^3 ∣ 60)
        ((pow_dvd_pow 2 (show 3 ≤ padicValNat 2 d by omega)).trans hpow)
    norm_num [cap, hp]
    exact_mod_cast (show 2 * padicValNat 2 d ≤ 4 by omega)
  · rw [hp] at hpow
    have hle : padicValNat 5 d ≤ 1 := by
      by_contra h
      exact (by decide : ¬ (5 : ℕ)^2 ∣ 60)
        ((pow_dvd_pow 5 (show 2 ≤ padicValNat 5 d by omega)).trans hpow)
    norm_num [cap, hp]
    exact_mod_cast hle

/-- A pair of integral factors with unit product consists of units. -/
private theorem tf_unit_pair {q : ℕ} [Fact q.Prime] {u v : PadicAlgCl q}
    (hu : JBound u 0 0) (hv : JBound v 0 0) (h : VExact q (u*v) 0) :
    JExact u 0 0 ∧ JExact v 0 0 := by
  obtain ⟨hu0, hv0⟩ := mul_ne_zero_iff.mp h.ne
  obtain ⟨a, ha⟩ := VExact.exists (p := q) hu0
  obtain ⟨b, hb⟩ := VExact.exists (p := q) hv0
  have hab := (ha.mul hb).unique h
  have ha0 := ha.bound_iff.mp hu.val
  have hb0 := hb.bound_iff.mp hv.val
  have ea : a = 0 := by linarith only [hab, ha0, hb0]
  have eb : b = 0 := by linarith only [hab, ha0, hb0]
  rw [ea] at ha
  rw [eb] at hb
  exact ⟨hu.exact ha, hv.exact hb⟩

/-- The primitive coordinates have integral derivatives, including at 2.
The cubic root of unity gives this without differentiating a quotient by 2. -/
private theorem tf_units {q : ℕ} [Fact q.Prime] (hq : q = 2 ∨ q = 5)
    {A B : ℕ} (hc : Nat.Coprime A B)
    (w : PadicAlgCl q) (hw : w^2 + w + 1 = 0) :
    JExact ((A : PadicAlgCl q) + (B : PadicAlgCl q) + w * (B : PadicAlgCl q)) 0 0 ∧
      JExact ((A : PadicAlgCl q) - w * (B : PadicAlgCl q)) 0 0 := by
  have hcub : w^3 = 1 := by linear_combination (w - 1) * hw
  have hj3 : JExact (w^3) 0 (0-0) := by
    rw [hcub, sub_self]
    exact JExact.one
  have hthree : VExact q ((3 : ℕ) : PadicAlgCl q) 0 := by
    simpa only [ite_eq_right (show q ≠ 3 by omega)] using
      (VExact.prime (p := q) Nat.prime_three)
  have hj : JExact w 0 0 := by simpa using hj3.of_pow hthree
  have ha : JBound (A : PadicAlgCl q) 0 0 := JBound.natCast A
  have hb : JBound (B : PadicAlgCl q) 0 0 := JBound.natCast B
  have hwb : JBound (w * (B : PadicAlgCl q)) 0 0 := by simpa using hj.bound.mul hb
  refine tf_unit_pair ((ha.add hb).add hwb) (ha.sub hwb) ?_
  have hprod : ((A : PadicAlgCl q) + (B : PadicAlgCl q) + w * (B : PadicAlgCl q)) *
      ((A : PadicAlgCl q) - w * (B : PadicAlgCl q)) =
      ((A^2 + A*B + B^2 : ℕ) : PadicAlgCl q) := by
    push_cast
    linear_combination - (B : PadicAlgCl q)^2 * hw
  rw [hprod]
  have hnd := tf_norm_not_dvd hq hc
  have hne : A^2 + A*B + B^2 ≠ 0 := fun h => hnd (h.symm ▸ dvd_zero q)
  simpa only [padicValNat.eq_zero_of_not_dvd hnd, Nat.cast_zero] using
    (VExact.natCast (p := q) hne)

private theorem tf_scale (p : Nat.Primes) {d z : ℕ} (hd : d ≠ 0)
    (hcap : 2 * (padicValNat p.val d : ℝ) ≤ cap p)
    {ω u v : PadicAlgCl p.val} (hP : P z ω = (d : PadicAlgCl p.val) * u)
    (hQ : Q z ω = (d : PadicAlgCl p.val) * v)
    (hu : JExact u 0 0) (hv : JExact v 0 0) : EqualData p z ω := by
  let a : ℝ := padicValNat p.val d
  have hdj : JExact (d : PadicAlgCl p.val) a (a - 1) := JExact.natCast hd
  refine ⟨a, Nat.cast_nonneg _, hcap, ⟨6 * padicValNat p.val d, by simp [a]⟩, ?_, ?_, ?_⟩
  · rw [hP]
    have hu' : JExact u 0 (0-1) := hu.mono (by norm_num)
    simpa only [add_zero] using hdj.mul_loss hu'
  · rw [hQ]
    have hv' : JExact v 0 (0-1) := hv.mono (by norm_num)
    simpa only [add_zero] using hdj.mul_loss hv'
  · rw [x, hP, hQ, mul_pow, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 3 hdj.val.ne),
      ← div_pow]
    have hq : JExact (u / v) 0 (0-0) := by simpa using hu.div hv
    simpa using hq.pow_loss 3

/-- At 2 and 5 the common factor is the full source of the valuation.
Cancelling it gives a unit cubic ratio with integral derivative. -/
theorem two_five (p : Nat.Primes) (hp : p.val = 2 ∨ p.val = 5)
    {z : ℕ} (hz : 30 < z) (ω : PadicAlgCl p.val) (hw : ω ^ 2 = -3) :
    EqualData p z ω := by
  obtain ⟨d, A, B, hd, hc, hA, hB⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_right (z+30) (show 0 < 2*z by omega))
  have h60 : d ∣ 60 := by
    have ha : d ∣ z+30 := hA.symm ▸ dvd_mul_left d A
    have hb : d ∣ 2*z := hB.symm ▸ dvd_mul_left d B
    have hdiff := Nat.dvd_sub (dvd_mul_of_dvd_right ha 2) hb
    rwa [show 2*(z+30) - 2*z = 60 by omega] at hdiff
  let w : PadicAlgCl p.val := (ω - 1) / 2
  have homega : ω = 2*w + 1 := by dsimp [w]; ring
  have hw2 : w^2 + w + 1 = 0 := by
    dsimp [w]
    linear_combination (1/4) * hw
  obtain ⟨hu, hv⟩ := tf_units hp hc w hw2
  have ha : (z : PadicAlgCl p.val) + 30 = (A : PadicAlgCl p.val) * (d : PadicAlgCl p.val) := by
    exact_mod_cast hA
  have hb : 2 * (z : PadicAlgCl p.val) = (B : PadicAlgCl p.val) * (d : PadicAlgCl p.val) := by
    exact_mod_cast hB
  refine tf_scale p hd.ne' (tf_cap p hp h60) ?_ ?_ hu hv
  · rw [P, homega]
    linear_combination ha + (1+w) * hb
  · rw [Q, homega]
    linear_combination ha - w * hb

end

end Hickerson.Six
