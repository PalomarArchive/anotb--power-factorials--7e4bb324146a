module

public import Ordered.Base

@[expose] public section

/-! # Consecutive integers from the multiplicative abc inequality -/

noncomputable section
open Real Finset Power373 Power373.TailLog
namespace Ordered

private theorem prime_product_log (n : ℕ) :
    log ((n.primeFactors.prod id : ℕ) : ℝ) = primeLog n := by
  rw [Nat.cast_prod]
  exact Real.log_prod (s := n.primeFactors) (f := fun p => (p : ℝ))
    fun p hp => (Nat.cast_pos.mpr (Nat.mem_primeFactors.mp hp).1.pos).ne'

private theorem consecutive_coprime (v : ℕ) :
    ({v, 1, v+1} : Set ℕ).Pairwise Nat.Coprime := by
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
    rw [hx, hy] at hxy ⊢ <;>
    first
    | exact False.elim (hxy rfl)
    | exact Nat.coprime_one_left _
    | exact Nat.coprime_one_right _
    | exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right v)
    | exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left v)

/-- Specialize to v + 1 and take logarithms. The nonnegative additive
constant is the positive part of the logarithm of the multiplier. -/
theorem pair_input_of_abc {ε : ℝ} (abc : ∃ C : ℝ, ∀ a b c : ℕ,
    0 < a → 0 < b → 0 < c → ({a,b,c} : Set ℕ).Pairwise Nat.Coprime → a+b=c →
    c < C * (((a*b*c).primeFactors.prod id : ℕ) : ℝ) ^ (1+ε)) :
    ∃ K : ℝ, 0 ≤ K ∧ PairInput (1+ε) K := by
  obtain ⟨C, bound⟩ := abc
  refine ⟨max 0 (log C), le_max_left _ _, ?_⟩
  intro v hv
  have h := bound v 1 (v+1) hv (by decide) (by omega) (consecutive_coprime v) rfl
  rw [mul_one] at h
  have hr : 0 < (((v*(v+1)).primeFactors.prod id : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun p hp => (Nat.mem_primeFactors.mp hp).1.pos)
  have hp := Real.rpow_pos_of_pos hr (1+ε)
  have hv' : 0 < ((v+1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hC : 0 < C := pos_of_mul_pos_left (hv'.trans h) hp.le
  have hl := Real.log_le_log hv' h.le
  rw [Real.log_mul hC.ne' hp.ne', Real.log_rpow hr, prime_product_log] at hl
  exact hl.trans (add_le_add (le_max_right _ _) le_rfl)

end Ordered
