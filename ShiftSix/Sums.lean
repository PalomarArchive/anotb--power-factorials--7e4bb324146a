module

public import ShiftSix.Base

@[expose] public section

/-! # Weighted sums of the local gains and the minimum terms -/

namespace Hickerson.Six

noncomputable section
set_option autoImplicit false

open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open scoped OAI.NumberTheory.Beal.Cyclic

def largeLog (m : ℕ) : ℝ :=
  ∑ p ∈ m.primeFactors.filter (fun p => 7 ≤ p), Real.log p

theorem sum_cap : HasPrimeSum cap (4 * log 2 + 3 * log 3 + 2 * log 5) := by
  have e := ((HasPrimeSum.single Nat.prime_two 4).add
     (HasPrimeSum.single Nat.prime_three 3)).add (HasPrimeSum.single (by decide : Nat.Prime 5) 2)
  simp only [Nat.cast_ofNat] at e
  refine e.congr ?_
  intro p
  by_cases h2 : p.val = 2
  · norm_num [cap,h2]
  by_cases h3 : p.val = 3
  · norm_num [cap,h3]
  simp [cap,h2,h3]

theorem sum_penalty : HasPrimeSum penalty
    (117 / 100 * log 2 + 126 / 100 * log 3 + 82 / 100 * log 5) := by
  have e := ((HasPrimeSum.single Nat.prime_two (117 / 100)).add
     (HasPrimeSum.single Nat.prime_three (126 / 100))).add
     (HasPrimeSum.single (by decide : Nat.Prime 5) (82 / 100))
  simp only [Nat.cast_ofNat] at e
  refine e.congr ?_
  intro p
  by_cases h2 : p.val = 2
  · norm_num [penalty,h2]
  by_cases h3 : p.val = 3
  · norm_num [penalty,h3]
  simp [penalty,h2,h3]

theorem sum_large {m : ℕ} (hm : 0 < m) :
    HasPrimeSum (fun p => if 7 ≤ p.val ∧ p.val ∣ m then 1 else 0) (largeLog m) := by
  constructor
  · refine (HasPrimeSum.factorization m).fin.subset ?_
    intro p hp
    have hh : 7 ≤ p.val ∧ p.val ∣ m := by
      by_contra h
      apply hp
      simp [h]
    have nz := Nat.Prime.factorization_pos_of_dvd p.property hm.ne' hh.2
    exact Nat.cast_ne_zero.mpr nz.ne'
  · let f (p : ℕ) : ℝ := (if 7 ≤ p ∧ p ∣ m then (1 : ℝ) else 0) * log p
    unfold largeLog
    refine (finsum_subtype_eq_finsum_cond (f := f) Nat.Prime).trans
      ((finsum_cond_eq_sum_of_cond_iff f
        (t := m.primeFactors.filter (fun p => 7 ≤ p)) ?_).trans ?_)
    · intro p hp
      have hh : 7 ≤ p ∧ p ∣ m := by by_contra h; simp [f,h] at hp
      simp [Nat.mem_primeFactors, hh.1, hh.2, hm.ne']
    · apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨h,h7⟩ := Finset.mem_filter.mp hp
      simp [f,h7,(Nat.mem_primeFactors.mp h).2.1]

theorem sum_gain {z : ℕ} (hz : 30 < z) :
    HasPrimeSum (gain z)
      (47 / 100 * log (F z) -
        (117 / 100 * log 2 + 126 / 100 * log 3 + 82 / 100 * log 5) -
         47 / 100 * largeLog (F z)) := by
  have h := (((HasPrimeSum.factorization (F z)).const_mul (47/100)).sub sum_penalty).sub
    ((sum_large (F_pos hz)).const_mul (47/100))
  refine h.congr ?_
  intro p
  simp [gain, mul_ite]

end

end Hickerson.Six
