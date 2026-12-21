module

public import Power373.TailLog
public import Power373.ValuationFactorial
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.PrimeFin

@[expose] public section

/-! # Additive weights on blocks and factorials

All counts use natural numbers. The small-prime set in Power373.TailLog
uses a strict cutoff, hence the argument P+1 throughout this extension. -/

noncomputable section
open Real Finset Power373 Power373.TailLog
namespace Ordered

def block (a k : ℕ) : ℕ := ∏ x ∈ Ioc a (a+k), x

def primeLog (x : ℕ) : ℝ := ∑ p ∈ x.primeFactors, log p

def radMass (a k : ℕ) : ℝ := ∑ x ∈ Ioc a (a+k), primeLog x

def theta (P : ℕ) : ℝ := ∑ p ∈ smallPrimes (P+1), log p

def lam (R P : ℕ) : ℝ := rate (P+1) / log R

def charge (R P x : ℕ) : ℝ := paid (P+1) x - lam R P * log x

def PairInput (b K : ℝ) : Prop :=
  ∀ v : ℕ, 1 ≤ v → log ((v+1 : ℕ) : ℝ) ≤ K + b * primeLog (v*(v+1))

theorem block_pos (a k : ℕ) : 0 < block a k := by
  exact prod_pos (fun x hx => lt_of_le_of_lt (Nat.zero_le a) (mem_Ioc.mp hx).1)

theorem block_fact (a k : ℕ) : a.factorial * block a k = (a+k).factorial := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    have h : block a (k+1) = (a+k+1)*block a k := by
      unfold block
      rw [show a + (k+1) = a+k+1 by omega, ← Finset.insert_Ioc_right_eq_Ioc_add_one (Nat.le_add_right a k)]
      simp
    rw [h, mul_left_comm, ih, show a+(k+1) = a+k+1 by omega, Nat.factorial_succ]

end Ordered
