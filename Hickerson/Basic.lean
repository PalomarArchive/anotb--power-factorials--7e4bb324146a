module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Log

@[expose] public section

namespace Hickerson

def block (n d : ℕ) : ℕ := ∏ i ∈ Finset.range d, (n - i)

structure Case (n d m : ℕ) (l : List ℕ) : Prop where
  hd : 2 ≤ d
  hm : 2 ≤ m
  hnm : m + d ≤ n
  mem : m ∈ l
  bounds : ∀ a ∈ l, 2 ≤ a ∧ a ≤ m
  prod : (l.map Nat.factorial).prod = block n d

def Listed (n d : ℕ) (l : List ℕ) : Prop :=
  (n = 9 ∧ d = 2 ∧ l.Perm [3, 3, 2]) ∨
  (n = 10 ∧ d = 3 ∧ l.Perm [6]) ∨
  (n = 10 ∧ d = 3 ∧ l.Perm [5, 3]) ∨
  (n = 16 ∧ d = 2 ∧ l.Perm [5, 2])

def wt (x : ℕ) := Nat.log2 (x ^ 256) + 1

def T (x : ℕ) :=
  ∑ p ∈ (Finset.range (x + 1)).filter (fun p => 5 ≤ p ∧ p.Prime), wt p

def s (d : ℕ) := d + d % 2

def reps (d : ℕ) :=
  ∑ p ∈ (Finset.range d).filter (fun p => 5 ≤ p ∧ p.Prime), ((d - 1) / p) * wt p

def rebates : List (ℕ × ℕ) :=
  [(2, 297), (3, 290), (4, 223), (5, 200), (6, 189),
    (8, 28), (10, 17), (20, 36), (30, 14), (40, 10)]

def loss (k : ℕ) : ℕ :=
  if k = 0 then 0 else
  1304 - (rebates.map (fun t => if t.1 ≤ k then t.2 else 0)).sum

def cost (a b d : ℕ) :=
  15 * (s d / 2) * 1000 * 256 + 1304 * (T b + reps d) -
    (rebates.map (fun t => t.2 * (T (a / t.1) - T (d - 1)))).sum

def budget (a b d : ℕ) := 2 + 3 * cost a b d / (410 * 256 * s d)

def Admissible (n d m : ℕ) : Prop :=
  ∀ a b : ℕ, 128 ≤ a → a ≤ m → m ≤ b →
    410 * (a * (wt a - 1 - 370)) ≤ 3 * cost a b d ∧ n < 2 ^ budget a b d

end Hickerson
