module

public import Ordered.Finite
public import OAI.NumberTheory.ABC.Main

@[expose] public section

/-! # Paired factorial products with a termwise gap of at least two -/

noncomputable section
open Real
namespace Ordered

theorem arithmetic : Arithmetic :=
  fun δ h => OAI.NumberTheory.ABC.abc.variants.lt_constant_mul δ h

/-- The total of the unmatched arguments and the logarithm of each left
argument obey a power bound, uniformly in the number of unmatched terms. -/
theorem polynomial_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (xs : List (ℕ × ℕ)) (us : List ℕ),
      xs ≠ [] →
      (∀ x ∈ xs, x.2 + 2 ≤ x.1) →
      (∀ x ∈ xs, 2 ≤ x.2) →
      (∀ x ∈ xs, ∀ u ∈ us, u ≤ x.2) →
      (∀ u ∈ us, 2 ≤ u) →
      (xs.map fun x => x.1.factorial).prod =
        (xs.map fun x => x.2.factorial).prod * (us.map Nat.factorial).prod →
      (us.sum:ℝ) ≤ C * (xs.length:ℝ)^(2+ε) ∧
        ∀ x ∈ xs, log x.1 ≤ C * (xs.length:ℝ)^(2+ε) :=
  numerical_from_arithmetic arithmetic ε hε

/-- All right lengths are included for each fixed left length. -/
theorem finite (s : ℕ) : FiniteAt s := by
  obtain ⟨_,_,h⟩ := from_arithmetic arithmetic 1 zero_lt_one
  exact finite_from_bound h s

end Ordered
