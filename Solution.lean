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

public import Hickerson.Statements
public import Hickerson.Classification
public import Power373.Main
public import AllPowers.Scope

@[expose] public section

/-!
# Erdős problem 373

The definition of S in Hickerson.Statements and the last three theorem
statements are reproduced from the Formal Conjectures project.
-/

open scoped Nat

namespace Erdos373

/-- All solutions of the factorial equation under the ordering and gap conditions. -/
theorem mem_S_iff (n : ℕ) (l : List ℕ) :
    (n, l) ∈ S ↔
      (n = 9 ∧ l = [7, 3, 3, 2]) ∨
      (n = 10 ∧ l = [7, 6]) ∨
      (n = 10 ∧ l = [7, 5, 3]) ∨
      (n = 16 ∧ l = [14, 5, 2]) :=
  mem_S_iff_of_cases Hickerson.allCases n l

theorem hickerson :
    S = {(9, [7, 3, 3, 2]), (10, [7, 6]), (10, [7, 5, 3]), (16, [14, 5, 2])} :=
  hickerson_of_cases Hickerson.allCases

theorem erdos_373 : S.Finite :=
  erdos_373_of_cases Hickerson.allCases

theorem erdos_373.variants.maximal_solution :
    (16, [14, 5, 2]) ∈ S ∧ ∀ s ∈ S, s.fst ≤ 16 :=
  erdos_373.variants.maximal_solution_of_cases Hickerson.allCases

theorem erdos_373.variants.suranyi :
    {(n, a, b) : ℕ × ℕ × ℕ | n ! = a ! * b ! ∧ 1 < n ∧ 1 < a ∧ 1 < b ∧ b ≤ a ∧ a + 1 ≠ n}
      = {(10, 7, 6)} :=
  erdos_373.variants.suranyi_of_cases Hickerson.allCases

end Erdos373
