/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Hickerson.Basic
public import Mathlib.Data.List.Defs
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

/-!
The definition of S and the three problem statements below follow
[Formal Conjectures #373](https://github.com/google-deepmind/formal-conjectures/blob/eba4bb653e77d345ced35adab1a25d20ca460701/FormalConjectures/ErdosProblems/373.lean).
All conclusions are parameterized by the classification of descending products.
-/

open Hickerson

open scoped Nat

namespace Erdos373

/--
Let `S` be the set of non-trivial solutions to the equation `n! = a₁! ··· aₖ!`
such that `a₁ ≥ ... ≥ aₖ` and `n-1 > a₁`.
-/
abbrev S : Set (ℕ × List ℕ) :=
  {(n, l) | n ! = (l.map Nat.factorial).prod ∧ l.Pairwise (· ≥ ·)
    ∧ l.headI < (n - 1 : ℕ) ∧ ∀ a ∈ l, 1 < a }

variable (allCases : ∀ n d m l, Case n d m l → Listed n d l)

include allCases

/-- The exact solutions, retaining the order and multiplicities of the factors. -/
theorem mem_S_iff_of_cases (n : ℕ) (l : List ℕ) :
    (n, l) ∈ S ↔
      (n = 9 ∧ l = [7, 3, 3, 2]) ∨
      (n = 10 ∧ l = [7, 6]) ∨
      (n = 10 ∧ l = [7, 5, 3]) ∨
      (n = 16 ∧ l = [14, 5, 2]) := by
  constructor
  · rintro ⟨he, hs, hh, hb⟩
    cases l with
    | nil =>
      change 0 < n - 1 at hh
      change n.factorial = 1 at he
      exact ((Nat.one_lt_factorial.mpr (show 1 < n by omega)).ne' he).elim
    | cons a l =>
      change a < n - 1 at hh
      rw [List.map_cons, List.prod_cons] at he
      have ha := hb a (List.mem_cons_self)
      cases l with
      | nil =>
        simp only [List.map_nil, List.prod_nil, Nat.mul_one] at he
        exact ((Nat.factorial_lt_of_lt (show 0 < a by omega) (show a < n by omega)).ne' he).elim
      | cons m l =>
        obtain ⟨hA, ho⟩ := List.pairwise_cons.mp hs
        have hma : m ≤ a := hA m List.mem_cons_self
        have hm := hb m (by simp)
        have hc : Case n (n-a) m (m :: l) := by
          refine ⟨by omega, hm, by omega, List.mem_cons_self, ?_, ?_⟩
          · intro b hbl
            refine ⟨hb b (List.mem_cons_of_mem _ hbl), ?_⟩
            rcases List.mem_cons.mp hbl with rfl | hbl
            · exact le_rfl
            · exact (List.pairwise_cons.mp ho).1 b hbl
          · have hprod := Nat.factorial_mul_descFactorial (Nat.sub_le n a)
            rw [show n - (n - a) = a by omega, Nat.descFactorial_eq_prod_range] at hprod
            exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos a) (he.symm.trans hprod.symm)
        rcases allCases _ _ _ _ hc with ⟨hn, hd, hp⟩ | ⟨hn, hd, hp⟩ |
          ⟨hn, hd, hp⟩ | ⟨hn, hd, hp⟩
        · exact Or.inl ⟨hn, congrArg₂ List.cons (show a = 7 by omega)
            (hp.eq_of_pairwise' ho (by decide))⟩
        · exact Or.inr (Or.inl ⟨hn, congrArg₂ List.cons (show a = 7 by omega)
            (hp.eq_of_pairwise' ho (by decide))⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hn, congrArg₂ List.cons (show a = 7 by omega)
            (hp.eq_of_pairwise' ho (by decide))⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hn, congrArg₂ List.cons (show a = 14 by omega)
            (hp.eq_of_pairwise' ho (by decide))⟩))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      simp only [S, Set.mem_ofPred_eq, List.forall_mem_cons, List.not_mem_nil,
        false_implies, implies_true] <;> decide +kernel

theorem hickerson_of_cases :
    S = {(9, [7, 3, 3, 2]), (10, [7, 6]), (10, [7, 5, 3]), (16, [14, 5, 2])} := by
  apply Set.ext
  rintro ⟨n, l⟩
  rw [mem_S_iff_of_cases allCases]
  simp

theorem erdos_373_of_cases : S.Finite := by
  rw [hickerson_of_cases allCases]
  simp

theorem erdos_373.variants.maximal_solution_of_cases :
    (16, [14, 5, 2]) ∈ S ∧ ∀ s ∈ S, s.fst ≤ 16 := by
  constructor
  · rw [mem_S_iff_of_cases allCases]
    simp
  · rintro ⟨n, l⟩ hs
    rw [mem_S_iff_of_cases allCases] at hs
    change n ≤ 16
    omega

theorem erdos_373.variants.suranyi_of_cases :
    {(n, a, b) : ℕ × ℕ × ℕ | n ! = a ! * b ! ∧ 1 < n ∧ 1 < a ∧ 1 < b ∧ b ≤ a ∧ a + 1 ≠ n}
      = {(10, 7, 6)} := by
  apply Set.ext
  rintro ⟨n, a, b⟩
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨he, _, ha, hb, hab, hne⟩
    have hlt : a.factorial < n.factorial := calc
      _ = a.factorial * 1 := (Nat.mul_one _).symm
      _ < a.factorial * b.factorial :=
        Nat.mul_lt_mul_of_pos_left (Nat.one_lt_factorial.mpr hb) (Nat.factorial_pos _)
      _ = _ := he.symm
    have han := (Nat.factorial_lt (show 0 < a by omega)).mp hlt
    have hs : (n, [a, b]) ∈ S := by
      refine ⟨by simp [he], by simp [hab], show a < n - 1 by omega, ?_⟩
      simp [ha, hb]
    rw [mem_S_iff_of_cases allCases] at hs
    simpa using hs
  · intro he
    cases he
    decide +kernel

end Erdos373
