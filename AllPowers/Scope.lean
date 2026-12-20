module

public import AllPowers.First
public import AllPowers.Generators
public import Hickerson.Classification
public import Hickerson.Statements
public import Power373.Main

@[expose] public section

/-! # Scope of the formal proof

This file uses the exponent-one classification and the uniform theorem
from the pinned release. It locates any exception to the full article
in a finite set. The large finite exclusion is separate from this file.
-/

namespace AllPowers

open Real

variable {n e : ℕ} {l : List ℕ}

private theorem one_index (hn : 2 ≤ n)
    (hl : ∀ u ∈ l, 2 ≤ u ∧ u + 2 ≤ n)
    (eq : n.factorial = (l.map Nat.factorial).prod) : n = 9 ∨ n = 10 ∨ n = 16 := by
  let ord : ℕ → ℕ → Bool := fun a b => decide (a ≥ b)
  let m := List.mergeSort l ord
  have hp : m.Perm l := List.mergeSort_perm l ord
  have hm (u : ℕ) (hu : u ∈ m) := hl u (hp.mem_iff.mp hu)
  have hsort : m.Pairwise (· ≥ ·) := by
    have hs := List.pairwise_mergeSort (le := ord)
      (by intro a b c; simp only [ord, decide_eq_true_eq]; omega)
      (by intro a b; simp only [ord, Bool.or_eq_true, decide_eq_true_eq]; omega) l
    simpa [m, ord] using hs
  have hh : m.headI < n - 1 := by
    cases hx : m with
    | nil => simp; omega
    | cons a t =>
      have := hm a (by rw [hx]; exact List.mem_cons_self)
      change a < n - 1
      omega
  have hS : (n,m) ∈ Erdos373.S := ⟨eq.trans (hp.map Nat.factorial).prod_eq.symm,
    hsort, hh, fun u hu => (hm u hu).1⟩
  rcases (Erdos373.mem_S_iff_of_cases Hickerson.allCases n m).mp hS with h|h|h|h <;> omega

/-- Every possible failure of the three-family list is in this range.
The exponent and number of factors are arbitrary. -/
theorem residual (hn : 2 ≤ n) (he : 0 < e)
    (hl : ∀ u ∈ l, 2 ≤ u ∧ u + 2 ≤ n)
    (eq : n.factorial ^ e = (l.map Nat.factorial).prod)
    (hf : ¬ Families n e l) :
    128 < n ∧ 1 < e ∧ log (log n) < (10 : ℝ)^100 := by
  have hb : 128 < n := lt_of_not_ge fun hs => hf ((first hn hs he hl).mp eq)
  refine ⟨hb, ?_, lt_of_not_ge fun hh => Power373.exclude n (by omega) hh e he l hl eq⟩
  by_contra h
  have : e = 1 := by omega
  have h1 := one_index hn hl (by simpa [this] using eq)
  omega

/-- The checked regions, including arbitrary order and repetitions. -/
theorem classification (hn : 2 ≤ n) (he : 0 < e)
    (h : n ≤ 128 ∨ e = 1 ∨ (10 : ℝ)^100 ≤ log (log n))
    (hl : ∀ u ∈ l, 2 ≤ u ∧ u + 2 ≤ n) :
    n.factorial ^ e = (l.map Nat.factorial).prod ↔ Families n e l := by
  refine ⟨fun eq => ?_, ofFamilies⟩
  by_contra hf
  obtain ⟨h1,h2,h3⟩ := residual hn he hl eq hf
  rcases h with h|h|h
  · omega
  · omega
  · exact (not_le_of_gt h3) h

/-- Even when both exponent and length can vary, the set of indices
with any unlisted identity is finite. -/
theorem counterexamples_finite :
    {n : ℕ | 2 ≤ n ∧ ∃ e : ℕ, 0 < e ∧ ∃ l : List ℕ,
      (∀ u ∈ l, 2 ≤ u ∧ u + 2 ≤ n) ∧ n.factorial ^ e = (l.map Nat.factorial).prod ∧
      ¬ Families n e l}.Finite := by
  apply Power373.finite_indices.subset
  rintro n ⟨hn,e,he,l,hl,eq,_⟩
  exact ⟨hn,e,he,l,hl,eq⟩

end AllPowers
