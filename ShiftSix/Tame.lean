module

public import ShiftSix.Base

@[expose] public section

/-! # Local data for the six shifts at primes at least seven -/

namespace Hickerson.Six

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

section

variable {p : ℕ} [Fact p.Prime] {ω : PadicAlgCl p}

private theorem tame_prime_unit (hp : 7 ≤ p) {q : ℕ} (hq : Nat.Prime q) (hlt : q < 7) :
    VExact p (q : PadicAlgCl p) 0 := by
  have h := VExact.prime (p := p) hq
  rwa [ite_eq_right (show p ≠ q by omega)] at h

private theorem tame_root (hp : 7 ≤ p) (hw : ω ^ 2 = -3) : JExact ω 0 0 := by
  have h3 := (JBound.natCast (p := p) 3).exact (tame_prime_unit hp Nat.prime_three (by decide))
  have hs : JExact (ω ^ 2) 0 (0 - 0) := by
    rw [hw]
    simpa using h3.neg
  simpa using hs.of_pow (tame_prime_unit hp Nat.prime_two (by decide))

private theorem tame_integral (z : ℕ) (hw : JExact ω 0 0) :
    JBound (P z ω) 0 0 ∧ JBound (Q z ω) 0 0 := by
  have h₀ : JBound (2 * (z : PadicAlgCl p) + 30) 0 0 := by
    simpa using JBound.natCast (p := p) (2 * z + 30)
  have h₁ : JBound (ω * (z : PadicAlgCl p)) 0 0 := by
    simpa using hw.bound.mul (JBound.natCast z)
  exact ⟨h₀.add h₁, h₀.sub h₁⟩

/-- An integral linear combination of the two entries is the unit 60ω. -/
private theorem tame_minimum (hp : 7 ≤ p) {z : ℕ} (hw : JExact ω 0 0)
    {a b : ℝ} (ha : VExact p (P z ω) a) (hb : VExact p (Q z ω) b) :
    min a b = 0 := by
  obtain ⟨hP, hQ⟩ := tame_integral z hw
  refine le_antisymm ?_ (le_min (ha.bound_iff.mp hP.val) (hb.bound_iff.mp hQ.val))
  have h₂ := tame_prime_unit hp Nat.prime_two (by decide)
  have h₃ := tame_prime_unit hp Nat.prime_three (by decide)
  have h₅ := tame_prime_unit hp (show Nat.Prime 5 by decide) (by decide)
  have h₆₀ : VExact p (60 : PadicAlgCl p) 0 := by
    have h := ((h₂.mul h₂).mul h₃).mul h₅
    norm_num at h
    exact h
  have hunit : VExact p (60 * ω) 0 := by simpa using h₆₀.mul hw.val
  have htwo : VBound p (2 : PadicAlgCl p) 0 := by simpa using h₂.bound
  have h := ((htwo.add hw.val.bound).mul hb.bound).sub_min
    ((htwo.sub hw.val.bound).mul ha.bound)
  have heq : (2 + ω) * Q z ω - (2 - ω) * P z ω = 60 * ω := by
    unfold P Q
    ring
  rw [heq, zero_add, zero_add, min_comm] at h
  exact hunit.bound_iff.mp h

/-- The nonunit entry inherits the loss bound from the integral norm. -/
private theorem tame_loss {u v : PadicAlgCl p} {a b c : ℝ}
    (hu : JBound u 0 0) (hv : JBound v 0 0) (ha : VExact p u a) (hb : VExact p v b)
    (huv : JExact (u * v) c (c - 1)) (hm : min a b = 0) :
    JExact u a (a - 1) := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab] at hm
    subst a
    exact (hu.exact ha).mono (by norm_num)
  · rw [min_eq_right hba] at hm
    subst b
    have hv' : JExact v 0 (0 - 1) := (hv.exact hb).mono (by norm_num)
    have ht := huv.div_loss hv'
    rw [mul_div_cancel_right₀ _ hb.ne, sub_zero] at ht
    have hc := (ha.mul hb).unique huv.val
    rw [add_zero] at hc
    rwa [hc]

/-- With unequal valuations the difference of sixth powers is a unit.
The scalar in the difference formula only needs to be integral. -/
private theorem tame_no_shift {z : ℕ} (hz : 30 < z) (hw : ω ^ 2 = -3) (hω : JExact ω 0 0)
    {a b : ℝ} (ha : VExact p (P z ω) a) (hb : VExact p (Q z ω) b)
    (hm : min a b = 0) (hne : a ≠ b) :
    (F z).factorization p = 0 := by
  have hd := (ha.pow 6).sub_of_ne (hb.pow 6)
    (mul_left_cancel₀ (show (6 : ℕ) ≠ (0 : ℝ) by norm_num) |>.mt hne)
  rw [← mul_min_of_nonneg _ _ (by positivity), hm, mul_zero, difference hz ω hw] at hd
  have hF := VExact.natCast (p := p) (F_pos hz).ne'
  have h360 : VBound p (-360 : PadicAlgCl p) 0 := by
    simpa using (VBound.natCast (p := p) (K := PadicAlgCl p) 360).neg
  have h := hd.bound_iff.mp ((h360.mul hω.val.bound).mul hF.bound)
  rw [zero_add, zero_add] at h
  rw [Nat.factorization_def _ (Fact.out : p.Prime)]
  exact_mod_cast le_antisymm h (by positivity)

private theorem tame_cube_unit {u : PadicAlgCl p} (hu : JExact u 0 0) :
    JExact (u ^ 3) 0 0 := by
  have h : JExact u 0 (0 - 0) := by simpa using hu
  simpa using h.pow_loss 3

end

/-- A nonzero integral valuation of the norm gives a gap of at least three after cubing. -/
private theorem tame_gap {a b : ℝ} {k : ℕ} (hs : a + b = k)
    (hm : min a b = 0) (hne : a ≠ b) : 3 ≤ |3 * a - 3 * b| := by
  have hk : 1 ≤ k := by
    by_contra! hk
    rw [show k = 0 by omega, Nat.cast_zero] at hs
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab] at hm
      exact hne (by linarith)
    · rw [min_eq_right hba] at hm
      exact hne (by linarith)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab] at hm
    exact (show (3 : ℝ) ≤ -(3 * a - 3 * b) by linarith).trans (neg_le_abs _)
  · rw [min_eq_right hba] at hm
    exact (show (3 : ℝ) ≤ 3 * a - 3 * b by linarith).trans (le_abs_self _)

/-- The two local alternatives of Appendix J, Section 4, at every prime at least seven. -/
theorem tame (p : Nat.Primes) (hp : 7 ≤ p.val) {z : ℕ} (hz : 30 < z)
    (ω : PadicAlgCl p.val) (hw : ω ^ 2 = -3) :
    EqualData p z ω ∨ UnequalData p z ω := by
  have hω := tame_root hp hw
  obtain ⟨hP, hQ⟩ := tame_integral z hω
  have hN := JExact.natCast (p := p.val) (show N z ≠ 0 by unfold N; positivity)
  rw [← norm_formula z ω hw] at hN
  obtain ⟨hP₀, hQ₀⟩ := mul_ne_zero_iff.mp hN.val.ne
  obtain ⟨a, ha⟩ := VExact.exists (p := p.val) hP₀
  obtain ⟨b, hb⟩ := VExact.exists (p := p.val) hQ₀
  have hm := tame_minimum hp hω ha hb
  by_cases hab : a = b
  · subst b
    rw [min_self] at hm
    subst a
    have ja := hP.exact ha
    have jb := hQ.exact hb
    left
    refine ⟨0, le_rfl, ?_, ⟨0, by simp⟩, ja.mono (by norm_num), jb.mono (by norm_num), ?_⟩
    · simp [cap, show p.val ≠ 2 by omega, show p.val ≠ 3 by omega, show p.val ≠ 5 by omega]
    · simpa [x] using (tame_cube_unit ja).div (tame_cube_unit jb)
  · right
    have ja := tame_loss hP hQ ha hb hN hm
    have jb := tame_loss hQ hP hb ha (by rw [mul_comm]; exact hN) (by rwa [min_comm])
    refine ⟨tame_no_shift hz hw hω ha hb hm hab, ?_, hP₀, hQ₀, 3 * a - 3 * b,
      tame_gap ((ha.mul hb).unique hN.val) hm hab, ?_⟩
    · rwa [ha.padVal, hb.padVal]
    · simpa [x] using (ja.pow_loss 3).div_loss (jb.pow_loss 3)

end

end Hickerson.Six
