module

public import AllPowers.ShiftBounds
public import Hickerson.SpectralPlaces

@[expose] public section

/-!
Finite places of the signed orientation with squared ratio t / d and t - d = s.
Subtracting the order of d from the original two-root gain suffices at every prime.
-/

namespace Hickerson.ShiftPair
noncomputable section
set_option autoImplicit false

open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Hickerson.PairEst
open scoped OAI.NumberTheory.Beal.Cyclic

def baseGain (U V : ℕ) (p : Nat.Primes) : ℝ :=
  gain p (U.factorization p.val) (V.factorization p.val)

theorem baseGain_finite (U V : ℕ) : (baseGain U V).HasFiniteSupport := by
  refine ((HasPrimeSum.two.fin.union HasPrimeSum.three.fin).union
    ((HasPrimeSum.factorization U).fin.union (HasPrimeSum.factorization V).fin)).subset ?_
  intro p hp
  by_contra hh
  have hp2 : p.val ≠ 2 := fun h => hh (.inl (.inl (by simp [Function.mem_support, h])))
  have hp3 : p.val ≠ 3 := fun h => hh (.inl (.inr (by simp [Function.mem_support, h])))
  have hm : U.factorization p.val = 0 := by
    by_contra h
    exact hh (.inr (.inl (by simp [Function.mem_support, h])))
  have hk : V.factorization p.val = 0 := by
    by_contra h
    exact hh (.inr (.inr (by simp [Function.mem_support, h])))
  apply hp
  rw [baseGain, hm, hk, gain_zero hp2 hp3]

private theorem int_jet (p : Nat.Primes) {t : ℤ} (ht : t ≠ 0) :
    JExact (t : PadicAlgCl p.val) (t.natAbs.factorization p.val : ℝ)
      ((t.natAbs.factorization p.val : ℝ) - 1) := by
  rw [Nat.factorization_def _ p.property]
  exact JExact.intCast ht

private theorem unit_jet (p : Nat.Primes) {t : ℤ} (ht : t ≠ 0)
    (h : t.natAbs.factorization p.val = 0) :
    JExact (t : PadicAlgCl p.val) 0 0 := by
  have hv := (int_jet p ht).val
  rw [h, Nat.cast_zero] at hv
  exact (JBound.intCast t).exact hv

private theorem div_unit (p : Nat.Primes) {x y : PadicAlgCl p.val} {m D : ℝ}
    (hx : JExact x m (m - D)) (hy : JExact y 0 0) (hD : 0 ≤ D) :
    JExact (x / y) m (m - D) := by
  simpa only [sub_zero] using hx.div_loss (hy.mono (sub_le_self 0 hD))

private theorem both_units (p : Nat.Primes) {t s d : ℤ} (hsub : t - d = s)
    (hcop : Nat.Coprime t.natAbs s.natAbs) (hl : d.natAbs.factorization p.val ≠ 0) :
    t.natAbs.factorization p.val = 0 ∧ s.natAbs.factorization p.val = 0 := by
  have dvd_iff (a : ℤ) : p.val ∣ a.natAbs ↔ (p.val : ℤ) ∣ a := by
    rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs]
  have hd : (p.val : ℤ) ∣ d := (dvd_iff d).mp
    (by_contra fun h => hl (Nat.factorization_eq_zero_of_not_dvd h))
  have hnot (ht : (p.val : ℤ) ∣ t) (hs : (p.val : ℤ) ∣ s) : False := by
    have := Nat.dvd_gcd ((dvd_iff t).mpr ht) ((dvd_iff s).mpr hs)
    rw [show t.natAbs.gcd s.natAbs = 1 from hcop] at this
    exact p.property.not_dvd_one this
  constructor
  · apply Nat.factorization_eq_zero_of_not_dvd
    rw [dvd_iff]
    intro h
    exact hnot h (hsub ▸ (dvd_sub h hd))
  · apply Nat.factorization_eq_zero_of_not_dvd
    rw [dvd_iff]
    intro h
    exact hnot (by simpa only [← hsub, sub_add_cancel] using dvd_add h hd) h

private theorem denominator_gain (p : Nat.Primes) {l : ℕ} (hl : l ≠ 0) :
    gain p 0 0 - (l : ℝ) ≤
      -(ShiftBounds.η p / 2) - max 0 (1 + ShiftBounds.e p - (l : ℝ) / 6) := by
  have hcut : ¬cut p ≤ 0 := by unfold cut; split <;> decide
  have he : 0 ≤ e p := by unfold e; split <;> norm_num
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hl
  have hmax : max 0 (1 + e p - (l : ℝ) / 6) ≤ e p + l :=
    max_le (by linarith only [he, hl']) (by linarith only [hl'])
  change gain p 0 0 - (l : ℝ) ≤ -(b p / 2) - max 0 (1 + e p - (l : ℝ) / 6)
  simp only [gain, ite_eq_right hcut, D, ite_true, Nat.cast_zero, zero_div, zero_add,
    zero_sub, min_eq_right (neg_nonpos.mpr he)]
  linarith only [hmax]

private theorem quotient_gains (p : Nat.Primes) {t s d : ℤ}
    (ht : t ≠ 0) (hs : s ≠ 0) (hd : d ≠ 0) (hsub : t - d = s)
    (hcop : Nat.Coprime t.natAbs s.natAbs)
    {z : PadicAlgCl p.val} (hz : z ^ 2 = (t : PadicAlgCl p.val) / d) :
    ∃ a a' : ℝ, Shape.hex.Local p q z a ∧ Shape.hex.Local p q (-z) a' ∧
      2 * (baseGain t.natAbs s.natAbs p - (d.natAbs.factorization p.val : ℝ)) ≤ a + a' := by
  by_cases hl : d.natAbs.factorization p.val = 0
  · have hd' := unit_jet p hd hl
    have hx : JExact (z ^ 2) (t.natAbs.factorization p.val : ℝ)
        ((t.natAbs.factorization p.val : ℝ) - (if t.natAbs.factorization p.val = 0 then 0 else 1)) := by
      rw [hz]
      refine div_unit p ?_ hd' (by split <;> norm_num)
      split
      next h => simpa [h] using unit_jet p ht h
      next => exact int_jet p ht
    have diff : JExact (z ^ 2 - 1) (s.natAbs.factorization p.val : ℝ)
        ((s.natAbs.factorization p.val : ℝ) - 1) := by
      have hdn : (d : PadicAlgCl p.val) ≠ 0 := by exact_mod_cast hd
      rw [hz, div_sub_one hdn, ← Int.cast_sub, hsub]
      exact div_unit p (int_jet p hs) hd' (by norm_num)
    rw [hl, Nat.cast_zero, sub_zero]
    exact root_gains p _ _ hx diff
  · obtain ⟨hm, hk⟩ := both_units p hsub hcop hl
    have hv := unit_jet p ht hm
    have good (x : PadicAlgCl p.val) (heq : x ^ 2 = (t : PadicAlgCl p.val) / d) :
        Shape.hex.Local p q x (gain p 0 0 - (d.natAbs.factorization p.val : ℝ)) :=
      (ShiftBounds.denominator p (by positivity) hv (int_jet p hd) heq).mono
        (denominator_gain p hl)
    rw [baseGain, hm, hk, two_mul]
    exact ⟨_, _, good z hz, good (-z) (by rw [neg_sq, hz]), le_rfl⟩

theorem finite_places {t s d : ℤ} (ht : t ≠ 0) (hs : s ≠ 0) (hd : d ≠ 0)
    (hsub : t - d = s) (hcop : Nat.Coprime t.natAbs s.natAbs)
    {r c : Qbar} (hr : r ^ 2 = (t : Qbar)) (hc : c ^ 2 = (d : Qbar))
    (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val) :
    ∃ f : Bool → ℝ,
      (∀ i, Shape.hex.Local p q (σ (rowX r i) / σ c) (f i) ∧
        Shape.hex.padMin (σ (rowX r i)) (σ c) ≤ 0) ∧
      Fintype.card Bool * (baseGain t.natAbs s.natAbs p -
        (d.natAbs.factorization p.val : ℝ)) ≤
          ∑ i, (f i + Shape.hex.padMin (σ (rowX r i)) (σ c)) := by
  have hr' (i : Bool) : σ (rowX r i) ^ 2 = (t : PadicAlgCl p.val) := by
    rw [← map_pow, row_sq hr, map_intCast]
  have hc' : σ c ^ 2 = (d : PadicAlgCl p.val) := by
    rw [← map_pow, hc, map_intCast]
  have hmin (i : Bool) : Shape.hex.padMin (σ (rowX r i)) (σ c) = 0 := by
    have hv := (int_jet p ht).val
    have hw := (int_jet p hd).val
    rw [← hr' i] at hv
    rw [← hc'] at hw
    rw [Shape.padMin, (hv.of_pow (by decide)).padVal, (hw.of_pow (by decide)).padVal]
    by_cases hl : d.natAbs.factorization p.val = 0
    · rw [hl, Nat.cast_zero, zero_div, min_eq_right (by positivity), mul_zero]
    · rw [(both_units p hsub hcop hl).1, Nat.cast_zero, zero_div, min_eq_left (by positivity), mul_zero]
  have hz : (σ r / σ c) ^ 2 = (t : PadicAlgCl p.val) / d := by
    rw [div_pow, hc', ← map_pow, hr, map_intCast]
  obtain ⟨a, a', ha, ha', total⟩ := quotient_gains p ht hs hd hsub hcop hz
  refine ⟨fun i => bif i then a else a', fun i => ⟨?_, (hmin i).le⟩, ?_⟩
  · cases i
    · simpa [rowX, neg_div] using ha'
    · simpa [rowX] using ha
  · simp only [hmin, add_zero, Fintype.card_bool, Nat.cast_ofNat, Fintype.sum_bool]
    exact total

end
end Hickerson.ShiftPair
