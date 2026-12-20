/-
Copyright 2025 The Formal Conjectures Authors.
SPDX-License-Identifier: Apache-2.0

Comparison specification only. This file contains only the statements, never the proofs. S and the three Erdős statements come from
google-deepmind/formal-conjectures, file FormalConjectures/ErdosProblems/373.lean
at eba4bb653e77d345ced35adab1a25d20ca460701. The first two declarations
record the complete list explicitly. This file is never imported by the proof.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.List.Defs
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

/-!
# Factorials that are products of smaller factorials

Erdős recorded Hickerson's conjecture in 1976. Removing the trivial family
that uses (n−1)! leaves four solutions, counting the factors with multiplicity
and ignoring their order. The second case for 10 is a different factorization.

For powers the lists need not be sorted. Finiteness is uniform over all
exponents. The exact lists below are proved for n ≤ 128, for exponent
one, and above the stated cutoff. The remaining indices are excluded
only in a separate computational manuscript.

These are detached specifications for Comparator. No proof imports this
file. All names below are proved separately in the Solution module or
its dependencies.
-/

open scoped Nat
namespace Erdos373

/-- All solutions with indices in [2,n−2], in decreasing order with ties allowed. -/
abbrev S : Set (ℕ × List ℕ) :=
  {(n, l) | n ! = (l.map Nat.factorial).prod ∧ l.Pairwise (· ≥ ·)
    ∧ l.headI < (n - 1 : ℕ) ∧ ∀ a ∈ l, 1 < a }

theorem mem_S_iff (n : ℕ) (l : List ℕ) :
    (n, l) ∈ S ↔
      (n = 9 ∧ l = [7, 3, 3, 2]) ∨
      (n = 10 ∧ l = [7, 6]) ∨
      (n = 10 ∧ l = [7, 5, 3]) ∨
      (n = 16 ∧ l = [14, 5, 2]) := by sorry

/-- Hickerson's complete four-solution list. -/
theorem hickerson :
    S = {(9, [7, 3, 3, 2]), (10, [7, 6]), (10, [7, 5, 3]), (16, [14, 5, 2])} := by sorry

theorem erdos_373 : S.Finite := by sorry

theorem erdos_373.variants.maximal_solution :
    (16, [14, 5, 2]) ∈ S ∧ ∀ s ∈ S, s.fst ≤ 16 := by sorry

theorem erdos_373.variants.suranyi :
    {(n, a, b) : ℕ × ℕ × ℕ | n ! = a ! * b ! ∧ 1 < n ∧ 1 < a ∧ 1 < b ∧ b ≤ a ∧ a + 1 ≠ n}
      = {(10, 7, 6)} := by sorry

end Erdos373

open Real Filter
namespace Power373

/-- The union of the possible indices across all positive exponents. -/
def indices : Set ℕ :=
  {n | 2 ≤ n ∧ ∃ e : ℕ, 0 < e ∧ ∃ l : List ℕ, (∀ u ∈ l, 2 ≤ u ∧ u + 2 ≤ n) ∧
    n.factorial ^ e = (l.map Nat.factorial).prod}

/-- A single explicit upper cutoff, with natural logarithms. -/
theorem exclude (n : ℕ) (hn : 4 ≤ n) (hh : (10 : ℝ)^100 ≤ log (log n))
    (e : ℕ) (he : 0 < e) (l : List ℕ) (hl : ∀ u ∈ l, 2 ≤ u ∧ u + 2 ≤ n) :
    n.factorial ^ e ≠ (l.map Nat.factorial).prod := by sorry

/-- For all sufficiently large indices, all positive powers are excluded. -/
theorem eventually_exclude :
    ∀ᶠ n : ℕ in atTop, ∀ e : ℕ, 0 < e → ∀ l : List ℕ,
      (∀ u ∈ l, 2 ≤ u ∧ u + 2 ≤ n) → n.factorial ^ e ≠ (l.map Nat.factorial).prod := by sorry

/-- This set is finite even if each index is allowed its own exponent. -/
theorem finite_indices : indices.Finite := by sorry

end Power373

namespace AllPowers

/-- The three formulas for the list of arguments up to permutation. -/
def Families (n e : ℕ) (l : List ℕ) : Prop :=
  (n = 9 ∧ ∃ j : ℕ, 2*j ≤ e ∧
    l.Perm (List.replicate e 7 ++ List.replicate (e-2*j) 2 ++
      List.replicate (2*e-j) 3 ++ List.replicate j 4)) ∨
  (n = 10 ∧ ∃ j : ℕ, j ≤ e ∧
    l.Perm (List.replicate e 7 ++ List.replicate (e-j) 3 ++
      List.replicate (e-j) 5 ++ List.replicate j 6)) ∨
  (n = 16 ∧ l.Perm (List.replicate e 14 ++ List.replicate e 2 ++ List.replicate e 5))

/-- The first exponent-one list at each of the three indices. -/
def firstGenerator : ℕ → List ℕ
  | 9 => [7, 2, 3, 3]
  | 10 => [7, 3, 5]
  | 16 => [14, 2, 5]
  | _ => []

/-- A primitive list of weight two at 9, and the other list of weight one at 10. -/
def secondGenerator : ℕ → List ℕ
  | 9 => [7, 7, 3, 3, 3, 4]
  | 10 => [7, 6]
  | _ => []

/-- Concatenation of a copies of the first list and b of the second. -/
def generatedList (n a b : ℕ) : List ℕ :=
  (List.replicate a (firstGenerator n)).flatten ++
    (List.replicate b (secondGenerator n)).flatten

/-- Exponent of the product of the copies, with weight two on the second list at 9. -/
def generatorWeight (n a b : ℕ) : ℕ := if n = 9 then a + 2*b else a + b

/-- The counts c produce the given solution at weight e. At 16 only the first is used. -/
def Generated (n e : ℕ) (l : List ℕ) (c : ℕ × ℕ) : Prop :=
  (n = 16 → c.2 = 0) ∧ e = generatorWeight n c.1 c.2 ∧
    l.Perm (generatedList n c.1 c.2)

variable {n e : ℕ} {l : List ℕ}

/-- Exact lists in the three formally covered regions. -/
theorem classification (hn : 2 ≤ n) (he : 0 < e)
    (h : n ≤ 128 ∨ e = 1 ∨ (10 : ℝ)^100 ≤ log (log n))
    (hl : ∀ u ∈ l, 2 ≤ u ∧ u + 2 ≤ n) :
    n.factorial ^ e = (l.map Nat.factorial).prod ↔ Families n e l := by sorry

/-- Unique decomposition at the three indices, in any order. -/
theorem generators (hn : n = 9 ∨ n = 10 ∨ n = 16) (he : 0 < e) :
    ((∀ u ∈ l, 2 ≤ u ∧ u + 2 ≤ n) ∧ n.factorial ^ e = (l.map Nat.factorial).prod) ↔
      ∃! c : ℕ × ℕ, Generated n e l c := by sorry

/-- The second generator at 9 is not a product of two exponent-one solutions. -/
theorem nine_square_primitive {u v : List ℕ}
    (hu : ∀ i ∈ u, 2 ≤ i ∧ i + 2 ≤ 9) (hv : ∀ i ∈ v, 2 ≤ i ∧ i + 2 ≤ 9)
    (eu : (9 : ℕ).factorial = (u.map Nat.factorial).prod)
    (ev : (9 : ℕ).factorial = (v.map Nat.factorial).prod) :
    ¬ (u ++ v).Perm (secondGenerator 9) := by sorry

end AllPowers
