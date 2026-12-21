module

public import Ordered.Consecutive
public import Ordered.Polynomial

@[expose] public section

/-! # From a consecutive radical bound to the full power estimate -/

noncomputable section
open Real
namespace Ordered

def Arithmetic : Prop := ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ a b c : ℕ,
    0 < a → 0 < b → 0 < c → ({a,b,c} : Set ℕ).Pairwise Nat.Coprime → a+b=c →
    c < C * (((a*b*c).primeFactors.prod id : ℕ) : ℝ) ^ (1+δ)

theorem from_arithmetic (abc : Arithmetic) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ BoundAt (2+ε) C := by
  let δ := min 1 (ε/2)
  have pos : 0 < δ := lt_min zero_lt_one (half_pos hε)
  obtain ⟨K,hK,hp⟩ := pair_input_of_abc (abc δ pos)
  have hlo : 1 ≤ 1+δ := by linarith
  have hhi : 1+δ ≤ 2 := by linarith only [show δ ≤ 1 from min_le_left _ _]
  obtain ⟨C,hC,bound⟩ := bound_from_pair hlo hhi hK hp
  have comp : 2*(1+δ) ≤ 2+ε := by linarith only [show δ ≤ ε/2 from min_le_right _ _]
  exact ⟨C,hC,raise_bound bound hC.le comp⟩

/-- A statement without any project-specific definitions in the conclusion. -/
theorem numerical_from_arithmetic (abc : Arithmetic) (ε : ℝ) (hε : 0 < ε) :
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
  from_arithmetic abc ε hε

end Ordered
