/-
Copyright 2026 Rahil Banthia
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.List.Defs
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Data.Multiset.AddSub

@[expose] public section

/-!
# Equal products of factorials

The arguments are integers at least two. Repetitions are allowed. Under a
gap of two between the two lists, a single constant bounds all arguments,
even when neither list has a length bound. Every identity is a product of
primitives that admit a common cutoff. There are exactly five primitives
when the arguments are at most 128. The remaining classification is open
in this formalization.

With a gap of two only within each matched pair, the lists may overlap.
The partners on the longer side must be its largest arguments. For any
positive ε, the sum of unpaired arguments and the logarithm of every
argument on the shorter side are at most a constant depending only on ε
times the number of pairs raised to the power 2 + ε.

The first two estimates concern a product at six shifts and the simultaneous
orders at two primes. The proofs are in Checked and its imports. This
independent specification imports only Mathlib.
-/

noncomputable section
open Real

namespace Hickerson.Six

theorem six {z n : ℕ} (hz : 30 < z) (hn : z + 30 ≤ n) (h : 10 ≤ log n) :
    47 / 100 * log (((z-30)*z*(z+6)*(z+10)*(z+15)*(z+30) : ℕ) : ℝ) ≤
      2 * log n + 8 + 47 / 100 *
        ∑ p ∈ ((z-30)*z*(z+6)*(z+10)*(z+15)*(z+30)).primeFactors.filter
          (fun p => 7 ≤ p), Real.log p := by sorry

end Hickerson.Six

namespace Hickerson.ShiftPair

theorem orders {n p q i j : ℕ}
    (hH : (1000000 : ℝ) ≤ log n) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp' : (p : ℝ) ≤ 2 * log n) (hq' : (q : ℝ) ≤ 2 * log n)
    (hi : (i : ℝ) ≤ (log n) ^ 4) (hj : (j : ℝ) ≤ (log n) ^ 4) :
    (padicValNat p (n-i) : ℝ) * log p + (padicValNat q (n-j) : ℝ) * log q <
      1791 / 1000 * log n := by sorry

end Hickerson.ShiftPair

namespace Separated

theorem exclude (n : ℕ) (hn : 4 ≤ n) (hh : (10 : ℝ)^100 ≤ log (log n))
    (xs ys : List ℕ) (hne : xs ≠ []) (hl : ∀ x ∈ xs, n ≤ x)
    (hr : ∀ y ∈ ys, 2 ≤ y ∧ y + 2 ≤ n) :
    (xs.map Nat.factorial).prod ≠ (ys.map Nat.factorial).prod := by sorry

theorem uniform_bound :
    ∃ C : ℕ, ∀ xs ys : List ℕ, xs ≠ [] → ys ≠ [] →
      (∀ y ∈ ys, 2 ≤ y) → (∀ x ∈ xs, ∀ y ∈ ys, y + 2 ≤ x) →
      (xs.map Nat.factorial).prod = (ys.map Nat.factorial).prod →
      ∀ t ∈ xs ++ ys, t < C := by sorry

abbrev Sides := Multiset ℕ × Multiset ℕ
def facProd (s : Multiset ℕ) : ℕ := (s.map Nat.factorial).prod
structure IsIdentity (s : Sides) : Prop where
  left : s.1 ≠ 0
  right : s.2 ≠ 0
  low : ∀ y ∈ s.2, 2 ≤ y
  gap : ∀ x ∈ s.1, ∀ y ∈ s.2, y + 2 ≤ x
  eq : facProd s.1 = facProd s.2

def Primitive (s : Sides) : Prop :=
  IsIdentity s ∧ ∀ t : Sides, IsIdentity t → t ≤ s → t = s

theorem finite_generation :
    ∃ B : Finset Sides, (∀ t, t ∈ B ↔ Primitive t) ∧
      ∀ s : Sides, IsIdentity s → ∃ L : List Sides, (∀ t ∈ L, t ∈ B) ∧ L.sum = s := by sorry
def Fits (n : ℕ) (s : Sides) : Prop :=
  (∀ x ∈ s.1, n ≤ x) ∧ (∀ y ∈ s.2, y + 2 ≤ n)

theorem exact_generation :
    ∃ B : Finset Sides, (∀ t, t ∈ B ↔ Primitive t) ∧
      ∀ s : Sides, IsIdentity s ↔
        ∃ (n : ℕ) (L : List Sides), L ≠ [] ∧ (∀ t ∈ L, t ∈ B ∧ Fits n t) ∧ L.sum = s := by sorry

def mixedNineTen (a b j u : ℕ) : Sides :=
  (Multiset.replicate a 9 + Multiset.replicate b 10,
   Multiset.replicate (a+b) 7 + Multiset.replicate u 6 +
   Multiset.replicate (b-u) 5 + Multiset.replicate j 4 +
   Multiset.replicate (2*a+b-u-j) 3 + Multiset.replicate (a-2*j) 2)

/-- All three right multiplicities equal the multiplicity of 16. -/
def pureSixteen (e : ℕ) : Sides :=
  (Multiset.replicate e 16,
   Multiset.replicate e 14 + Multiset.replicate e 5 + Multiset.replicate e 2)

/-- The two disjoint families with their parameter constraints. -/
def Formulas (s : Sides) : Prop :=
  (∃ a b j u : ℕ, 0 < a+b ∧ 2*j ≤ a ∧ u ≤ b ∧ s = mixedNineTen a b j u) ∨
  (∃ e : ℕ, 0 < e ∧ s = pureSixteen e)

def fiveFormulas : Finset Sides :=
  {mixedNineTen 1 0 0 0, mixedNineTen 2 0 1 0, mixedNineTen 0 1 0 1,
    mixedNineTen 0 1 0 0, pureSixteen 1}

theorem formulas_iff (s : Sides) :
    (IsIdentity s ∧ ((∀ x ∈ s.1, x = 9 ∨ x = 10) ∨ ∀ x ∈ s.1, x = 16)) ↔
      Formulas s := by sorry

theorem mixedNineTen_injective {a b j u a' b' j' u' : ℕ}
    (h : mixedNineTen a b j u = mixedNineTen a' b' j' u') :
    a = a' ∧ b = b' ∧ j = j' ∧ u = u' := by sorry

theorem pureSixteen_injective {e e' : ℕ} (h : pureSixteen e = pureSixteen e') : e = e' := by sorry

theorem fiveFormulas_card : fiveFormulas.card = 5 := by sorry

theorem primitive_formulas_iff (s : Sides) :
    (Primitive s ∧ ((∀ x ∈ s.1, x = 9 ∨ x = 10) ∨ ∀ x ∈ s.1, x = 16)) ↔
      s ∈ fiveFormulas := by sorry

theorem through_128 (s : Sides) :
    (IsIdentity s ∧ ∀ x ∈ s.1, x ≤ 128) ↔ Formulas s := by sorry

theorem five_through_128 (s : Sides) :
    (Primitive s ∧ ∀ x ∈ s.1, x ≤ 128) ↔ s ∈ fiveFormulas := by sorry

theorem cutoff_bound (s : Sides) (h : IsIdentity s) (n : ℕ) (fit : Fits n s) :
    Real.log (Real.log n) < (10 : ℝ)^100 := by sorry

theorem residual :
    ∃ E : Finset Sides,
      (∀ t, t ∈ E ↔ Primitive t ∧ t ∉ fiveFormulas) ∧
      (∀ t ∈ E, ∃ x ∈ t.1, 128 < x) ∧
      ∀ s, IsIdentity s → (¬ Formulas s ↔ ∃ t ∈ E, t ≤ s) := by sorry

theorem classification_iff :
    (∀ s, IsIdentity s ↔ Formulas s) ↔
    (∀ t, Primitive t ↔ t ∈ fiveFormulas) := by sorry

end Separated
end

noncomputable section
open Real
namespace Ordered

def FiniteAt (s : ℕ) : Prop :=
  {p : List (ℕ × ℕ) × List ℕ |
    p.1.length = s ∧ p.1 ≠ [] ∧
    (∀ x ∈ p.1, x.2 + 2 ≤ x.1) ∧
    (∀ x ∈ p.1, 2 ≤ x.2) ∧
    (∀ x ∈ p.1, ∀ u ∈ p.2, u ≤ x.2) ∧
    (∀ u ∈ p.2, 2 ≤ u) ∧
    (p.1.map fun x => x.1.factorial).prod =
      (p.1.map fun x => x.2.factorial).prod * (p.2.map Nat.factorial).prod}.Finite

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
  by sorry

theorem finite (s : ℕ) : FiniteAt s := by sorry

end Ordered

end
