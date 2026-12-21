module

public import ShiftPair.Orientation
public import Hickerson.SpectralPair

@[expose] public section

/-! Combining the two signed orientations gives the coprime input bound (P). -/

namespace Hickerson.ShiftPair
noncomputable section
set_option autoImplicit false

open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Hickerson.PairEst

/-- The loss sum in (P), using the integer table in Hickerson.Basic. -/
def pairLoss (W : ℕ) : ℝ :=
  ∑ p ∈ W.primeFactors.filter (fun p => 5 ≤ p),
    ((loss (padicValNat p W) : ℝ) / 1000) * log p

theorem loss_sum (W : ℕ) :
    HasPrimeSum (fun p => tameLoss p (W.factorization p.val)) (pairLoss W) := by
  constructor
  · refine (HasPrimeSum.factorization W).fin.subset ?_
    intro p hp
    have h : W.factorization p.val ≠ 0 := by
      intro h0
      apply hp
      change tameLoss p (W.factorization p.val) = 0
      simp [tameLoss, h0, loss]
    simpa [Function.mem_support] using h
  · let f (p : ℕ) :=
      (if 5 ≤ p then (loss (W.factorization p) : ℝ) / 1000 else 0) * log p
    unfold pairLoss
    refine (finsum_subtype_eq_finsum_cond (f := f) Nat.Prime).trans
      ((finsum_cond_eq_sum_of_cond_iff f (t := W.primeFactors.filter (fun p => 5 ≤ p)) ?_).trans ?_)
    · intro p hp
      have h5 : 5 ≤ p := by by_contra h; simp [f, h] at hp
      have h : W.factorization p ≠ 0 := by intro h; simp [f, h, loss] at hp
      have hm : p ∈ W.primeFactors := Finsupp.mem_support_iff.mpr h
      exact iff_of_true (Nat.prime_of_mem_primeFactors hm) (Finset.mem_filter.mpr ⟨hm, h5⟩)
    · apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨hm, h5⟩ := Finset.mem_filter.mp hp
      simp only [f, ite_eq_left h5, Nat.factorization_def W (Nat.prime_of_mem_primeFactors hm)]

private theorem combined_at {U V : ℕ} (hU : 0 < U) (hV : 0 < V)
    (cop : Nat.Coprime U V) (p : Nat.Primes) :
    47 / 100 * ((U * V).factorization p.val : ℝ) -
      tameLoss p ((U * V).factorization p.val) - 4 * e p - 3 * b p ≤
      baseGain U V p + baseGain V U p := by
  have h : U.factorization p.val = 0 ∨ V.factorization p.val = 0 := by
    by_cases hu : p.val ∣ U
    · right
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hv
      have := Nat.dvd_gcd hu hv
      rw [show U.gcd V = 1 from cop] at this
      exact p.property.not_dvd_one this
    · exact .inl (Nat.factorization_eq_zero_of_not_dvd hu)
  rw [Nat.factorization_mul hU.ne' hV.ne', Finsupp.add_apply]
  exact combined p _ _ h

private theorem combined_sum {U V : ℕ} (hU : 0 < U) (hV : 0 < V)
    (cop : Nat.Coprime U V) :
    47 / 100 * log ((U * V : ℕ) : ℝ) - pairLoss (U * V) - 4 * log 2 - 3 * log 3 ≤
      primeSum (baseGain U V) + primeSum (baseGain V U) := by
  have lo := ((((HasPrimeSum.factorization (U * V)).const_mul (47 / 100)).sub
    (loss_sum (U * V))).sub (HasPrimeSum.two.const_mul 4)).sub (HasPrimeSum.three.const_mul 3)
  have has (x y : ℕ) : HasPrimeSum (baseGain x y) (primeSum (baseGain x y)) :=
    ⟨baseGain_finite x y, rfl⟩
  have hi := (has U V).add (has V U)
  rw [← lo.eq, ← hi.eq]
  apply finsum_le_finsum (lo.fin.mul_left _) (hi.fin.mul_left _)
  intro p
  exact mul_le_mul_of_nonneg_right (combined_at hU hV cop p)
    (Real.log_nonneg (by exact_mod_cast p.property.one_le))

/-- The denominator is U−V in both applications, regardless of the ordering of U and V. -/
theorem coprime_of_global (global : Global Shape.Local) (U V : ℕ)
    (hU : 0 < U) (hV : 0 < V) (hne : U ≠ V) (cop : Nat.Coprime U V) :
    let C := ((U : ℤ) - V).natAbs
    47 / 100 * log ((U * V : ℕ) : ℝ) ≤
      height U C + height V C + 2 * spectralConstant + 4 * log 2 + 3 * log 3 +
        2 * log C + pairLoss (U * V) := by
  have left := orientation global (t := U) (s := V) (d := (U : ℤ) - V)
    (by omega) (by omega) (by omega) (by omega) (by simpa using cop)
  have right := orientation global (t := -(V : ℤ)) (s := -(U : ℤ)) (d := (U : ℤ) - V)
    (by omega) (by omega) (by omega) (by omega) (by simpa using cop.symm)
  simp only [Int.natAbs_neg, Int.natAbs_natCast] at left right
  dsimp only
  linarith only [left, right, combined_sum hU hV cop]

end
end Hickerson.ShiftPair
