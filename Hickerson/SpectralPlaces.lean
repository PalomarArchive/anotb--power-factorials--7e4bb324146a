module

public import Hickerson.SpectralLocal

@[expose] public section

/-! The finite-place hypotheses for the pair of square roots of an integer. -/

namespace Hickerson.PairEst

noncomputable section

open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open scoped OAI.NumberTheory.Beal.Cyclic

def gainAt (t : ℤ) (p : Nat.Primes) : ℝ :=
  gain p (t.natAbs.factorization p.val) ((t - 1).natAbs.factorization p.val)

theorem gain_finite (t : ℤ) : (gainAt t).HasFiniteSupport := by
  refine ((HasPrimeSum.two.fin.union HasPrimeSum.three.fin).union
    ((HasPrimeSum.factorization t.natAbs).fin.union
      (HasPrimeSum.factorization (t - 1).natAbs).fin)).subset ?_
  intro p hp
  by_contra hh
  have hp2 : p.val ≠ 2 := fun h => hh (.inl (.inl (by simp [Function.mem_support, h])))
  have hp3 : p.val ≠ 3 := fun h => hh (.inl (.inr (by simp [Function.mem_support, h])))
  have hm : t.natAbs.factorization p.val = 0 := by
    by_contra h
    exact hh (.inr (.inl (by simp [Function.mem_support, h])))
  have hk : (t - 1).natAbs.factorization p.val = 0 := by
    by_contra h
    exact hh (.inr (.inr (by simp [Function.mem_support, h])))
  apply hp
  rw [gainAt, hm, hk, gain_zero hp2 hp3]

def rowX (r : Qbar) (i : Bool) : Qbar := bif i then r else -r

theorem row_sq {t : ℤ} {r : Qbar} (hr : r ^ 2 = (t : Qbar)) (i : Bool) :
    rowX r i ^ 2 = (t : Qbar) := by
  cases i <;> simp [rowX, hr]

private theorem int_exact (p : Nat.Primes) {t : ℤ} (ht : t ≠ 0)
    {z : PadicAlgCl p.val} (hz : z ^ 2 = (t : PadicAlgCl p.val)) :
    JExact (z ^ 2) (t.natAbs.factorization p.val : ℝ)
      ((t.natAbs.factorization p.val : ℝ) - (if t.natAbs.factorization p.val = 0 then 0 else 1)) := by
  rw [hz]
  have hx : JExact (t : PadicAlgCl p.val) (t.natAbs.factorization p.val : ℝ)
      ((t.natAbs.factorization p.val : ℝ) - 1) := by
    rw [Nat.factorization_def _ p.property]
    exact JExact.intCast ht
  split
  next h =>
    have hv := hx.val
    rw [h, Nat.cast_zero] at hv
    simpa [h] using (JBound.intCast t).exact hv
  next => exact hx

theorem finite_places {t : ℤ} (ht : t ≠ 0) (ht' : t ≠ 1)
    {r : Qbar} (hr : r ^ 2 = (t : Qbar))
    (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val) :
    ∃ f : Bool → ℝ,
      (∀ i, Shape.hex.Local p q (σ (rowX r i) / σ 1) (f i) ∧
        Shape.hex.padMin (σ (rowX r i)) (σ 1) ≤ 0) ∧
      Fintype.card Bool * gainAt t p ≤
        ∑ i, (f i + Shape.hex.padMin (σ (rowX r i)) (σ 1)) := by
  have hh (i : Bool) : σ (rowX r i) ^ 2 = (t : PadicAlgCl p.val) := by
    rw [← map_pow, row_sq hr, map_intCast]
  have hmin (i : Bool) : Shape.hex.padMin (σ (rowX r i)) (σ 1) = 0 := by
    have hv := ((int_exact p ht (hh i)).val.of_pow (by decide)).padVal
    rw [Shape.padMin, map_one, hv, VExact.one.padVal, min_eq_right (by positivity), mul_zero]
  have hdiff : JExact (σ r ^ 2 - 1) ((t - 1).natAbs.factorization p.val : ℝ)
      (((t - 1).natAbs.factorization p.val : ℝ) - 1) := by
    rw [← map_pow, hr, map_intCast, ← Int.cast_one (R := PadicAlgCl p.val),
      ← Int.cast_sub, Nat.factorization_def _ p.property]
    exact JExact.intCast (sub_ne_zero.mpr ht')
  obtain ⟨a, a', ha, ha', total⟩ :=
    root_gains p _ _ (int_exact p ht (show σ r ^ 2 = (t : PadicAlgCl p.val) from hh true)) hdiff
  refine ⟨fun i => bif i then a else a', fun i => ⟨?_, (hmin i).le⟩, ?_⟩
  · cases i
    · simpa [rowX] using ha'
    · simpa [rowX] using ha
  · simp only [hmin, add_zero, Fintype.card_bool, Nat.cast_ofNat, Fintype.sum_bool]
    exact total

end

end Hickerson.PairEst
