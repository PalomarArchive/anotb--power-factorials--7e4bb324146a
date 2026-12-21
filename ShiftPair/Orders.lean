module

public import ShiftPair.Radical

@[expose] public section

/-!
Controlling the orders of two distinct primes.
Subtracting one copy of each prime converts the full logarithm into its excess
over the logarithm of the radical.
-/

namespace Hickerson.ShiftPair
noncomputable section
set_option autoImplicit false

open Real

private theorem two_terms {S : Finset ℕ} {f : ℕ → ℝ} {p q : ℕ} (hne : p ≠ q)
    (hs : ∀ r ∈ S, 0 ≤ f r) (hp : p ∉ S → f p ≤ 0) (hq : q ∉ S → f q ≤ 0) :
    f p + f q ≤ ∑ r ∈ S, f r := by
  by_cases h₁ : p ∈ S
  · by_cases h₂ : q ∈ S
    · have hsub : ({p, q} : Finset ℕ) ⊆ S := by
        intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact h₁
        · exact h₂
      simpa [hne] using Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r hr _ => hs r hr)
    · exact (add_le_of_nonpos_right (hq h₂)).trans (Finset.single_le_sum hs h₁)
  · by_cases h₂ : q ∈ S
    · exact (add_le_of_nonpos_left (hp h₁)).trans (Finset.single_le_sum hs h₂)
    · exact (add_nonpos (hp h₁) (hq h₂)).trans (Finset.sum_nonneg hs)

/-- Use c = 0 at one offset, and c = 1 on the product at two distinct offsets. -/
private theorem two_orders (W : ℕ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    ((padicValNat p W : ℝ) - c) * log p + ((padicValNat q W : ℝ) - c) * log q ≤
      log W - c * log (radical W) := by
  let f (r : ℕ) := ((W.factorization r : ℝ) - c) * log r
  have sum : ∑ r ∈ W.primeFactors, f r = log W - c * log (radical W) := by
    rw [Real.log_nat_eq_sum_factorization W, log_radical, Finsupp.sum, Nat.support_factorization,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun r _ => sub_mul _ _ _)
  have outside (r : ℕ) (hr : r.Prime) (h : r ∉ W.primeFactors) : f r ≤ 0 := by
    have h0 : W.factorization r = 0 := by
      by_contra h'
      exact h (Finsupp.mem_support_iff.mpr h')
    unfold f
    rw [h0, Nat.cast_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc)
      (log_nonneg (by exact_mod_cast hr.one_le))
  rw [← sum, ← Nat.factorization_def W hp, ← Nat.factorization_def W hq]
  refine two_terms hne ?_ (outside p hp) (outside q hq)
  intro r hr
  obtain ⟨hpr, hd, hW⟩ := Nat.mem_primeFactors.mp hr
  have hv : 1 ≤ (W.factorization r : ℝ) :=
    by exact_mod_cast hpr.factorization_pos_of_dvd hW hd
  exact mul_nonneg (sub_nonneg.mpr (hc'.trans hv)) (log_nonneg (by exact_mod_cast hpr.one_le))

theorem same_offset_orders (a : ℕ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    (padicValNat p a : ℝ) * log p + (padicValNat q a : ℝ) * log q ≤ log a := by
  simpa only [sub_zero, zero_mul] using two_orders a hp hq hne 0 le_rfl zero_le_one

theorem two_offset_orders {a b p q : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    (padicValNat p a : ℝ) * log p + (padicValNat q b : ℝ) * log q +
      log (radical (a * b)) ≤ log ((a * b : ℕ) : ℝ) + log p + log q := by
  have sum := two_orders (a * b) hp hq hne 1 zero_le_one le_rfl
  have h₁ : (padicValNat p a : ℝ) ≤ padicValNat p (a * b) := by
    rw [← Nat.factorization_def a hp, ← Nat.factorization_def _ hp,
      Nat.factorization_mul ha hb, Finsupp.add_apply, Nat.cast_add]
    exact le_add_of_nonneg_right (by positivity)
  have h₂ : (padicValNat q b : ℝ) ≤ padicValNat q (a * b) := by
    rw [← Nat.factorization_def b hq, ← Nat.factorization_def _ hq,
      Nat.factorization_mul ha hb, Finsupp.add_apply, Nat.cast_add]
    exact le_add_of_nonneg_left (by positivity)
  have hpl : 0 ≤ log p := log_nonneg (by exact_mod_cast hp.one_le)
  have hql : 0 ≤ log q := log_nonneg (by exact_mod_cast hq.one_le)
  linarith only [sum, mul_le_mul_of_nonneg_right h₁ hpl, mul_le_mul_of_nonneg_right h₂ hql]

end
end Hickerson.ShiftPair
