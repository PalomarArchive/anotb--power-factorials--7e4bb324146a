module

public import Hickerson.SpectralGlobal

@[expose] public section

/-! Combining the estimates for X and 1−X gives the finite pair estimate. -/

namespace Hickerson.PairEst

noncomputable section

open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

private def costAt (X : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (X + 1)).filter (fun p => 5 ≤ p ∧ p.Prime),
    ((loss (padicValNat p (X * (X - 1))) : ℝ) / 1000) * log p

private theorem sum_loss (X : ℕ) (hX : 2 ≤ X) :
    HasPrimeSum (fun p => tameLoss p ((X * (X - 1)).factorization p.val)) (costAt X) := by
  let w := X * (X - 1)
  have hx : X ≠ 0 := by omega
  have hy : X - 1 ≠ 0 := by omega
  have hlarge (p : ℕ) (hp : X < p) : w.factorization p = 0 := by
    have h1 : ¬ p ∣ X := fun h => hp.not_ge (Nat.le_of_dvd (by omega) h)
    have h2 : ¬ p ∣ X - 1 := fun h => by have := Nat.le_of_dvd (by omega : 0 < X - 1) h; omega
    rw [show w = X * (X - 1) from rfl, Nat.factorization_mul hx hy, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd h1, Nat.factorization_eq_zero_of_not_dvd h2, add_zero]
  constructor
  · refine (HasPrimeSum.factorization w).fin.subset ?_
    intro p hp
    have h : w.factorization p.val ≠ 0 := by
      intro h0
      apply hp
      change tameLoss p (w.factorization p.val) = 0
      simp [tameLoss, h0, loss]
    simpa [Function.mem_support] using h
  · let f (p : ℕ) :=
      (if 5 ≤ p then (loss (w.factorization p) : ℝ) / 1000 else 0) * log p
    unfold costAt
    refine (finsum_subtype_eq_finsum_cond (f := f) Nat.Prime).trans
      ((finsum_cond_eq_sum_of_cond_iff f
        (t := (Finset.range (X + 1)).filter (fun p => 5 ≤ p ∧ p.Prime)) ?_).trans ?_)
    · intro p hp
      have h5 : 5 ≤ p := by by_contra h; simp [f, h] at hp
      have hle : p ≤ X := by
        by_contra! h
        simp [f, hlarge p h, loss] at hp
      simp [h5, Nat.lt_succ_of_le hle]
    · apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨_, h5, hpr⟩ := Finset.mem_filter.mp hp
      simp only [f, ite_eq_left h5, Nat.factorization_def w hpr, w]

private theorem pointwise (X : ℕ) (hX : 2 ≤ X) (p : Nat.Primes) :
    47 / 100 * ((X * (X - 1)).factorization p.val : ℝ) -
      tameLoss p ((X * (X - 1)).factorization p.val) - 4 * e p - 3 * b p ≤
      gainAt X p + gainAt (1 - (X : ℤ)) p := by
  have hx : X ≠ 0 := by omega
  have hy : X - 1 ≠ 0 := by omega
  have cop : X.factorization p.val = 0 ∨ (X - 1).factorization p.val = 0 := by
    by_cases h : p.val ∣ X
    · right
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      exact p.property.not_dvd_one (by
        simpa only [show X - (X - 1) = 1 by omega] using Nat.dvd_sub h hd)
    · exact .inl (Nat.factorization_eq_zero_of_not_dvd h)
  have ha : ((X : ℤ) - 1).natAbs = X - 1 := by omega
  have hb : (1 - (X : ℤ)).natAbs = X - 1 := by omega
  have hc : (1 - (X : ℤ) - 1).natAbs = X := by omega
  simp only [gainAt, Int.natAbs_natCast, ha, hb, hc, Nat.factorization_mul hx hy, Finsupp.add_apply]
  exact combined p _ _ cop

private theorem opposite_sum (X : ℕ) (hX : 2 ≤ X) :
    47 / 100 * log ((X * (X - 1) : ℕ) : ℝ) - costAt X - 4 * log 2 - 3 * log 3 ≤
      primeSum (gainAt X) + primeSum (gainAt (1 - (X : ℤ))) := by
  have lo := ((((HasPrimeSum.factorization (X * (X - 1))).const_mul (47 / 100)).sub
    (sum_loss X hX)).sub (HasPrimeSum.two.const_mul 4)).sub (HasPrimeSum.three.const_mul 3)
  have has (t : ℤ) : HasPrimeSum (gainAt t) (primeSum (gainAt t)) := ⟨gain_finite t, rfl⟩
  have hi := (has X).add (has (1 - (X : ℤ)))
  rw [← lo.eq, ← hi.eq]
  apply finsum_le_finsum (lo.fin.mul_left _) (hi.fin.mul_left _)
  intro p
  exact mul_le_mul_of_nonneg_right (pointwise X hX p)
    (Real.log_nonneg (by exact_mod_cast p.property.one_le))

theorem pair_of_global (global : Global Shape.Local) (X : ℕ) (hX : 2 ≤ X)
    (hlog : 27 ≤ log ((X - 1 : ℕ) : ℝ)) :
    (41 / 300 : ℝ) * log ((X * (X - 1) : ℕ) : ℝ) ≤
      10 + ∑ p ∈ (Finset.range (X + 1)).filter (fun p => 5 ≤ p ∧ p.Prime),
        ((loss (padicValNat p (X * (X - 1))) : ℝ) / 1000) * log p := by
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hy : 0 < ((X - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < X - 1 by omega)
  have big := hlog.trans (Real.log_le_log hy (show ((X - 1 : ℕ) : ℝ) ≤ X by
    exact_mod_cast Nat.sub_le X 1))
  have ha : (X : ℤ).natAbs = X := by omega
  have hb : (1 - (X : ℤ)).natAbs = X - 1 := by omega
  have left := one_orientation global X (by omega) (by omega) (by rwa [ha])
  have right := one_orientation global (1 - (X : ℤ)) (by omega) (by omega) (by rwa [hb])
  rw [ha] at left
  rw [hb] at right
  have total := opposite_sum X hX
  change (41 / 300 : ℝ) * log ((X * (X - 1) : ℕ) : ℝ) ≤ 10 + costAt X
  rw [Nat.cast_mul, Real.log_mul hx.ne' hy.ne'] at total ⊢
  linarith only [total, left, right, total_expense]

end

end Hickerson.PairEst
