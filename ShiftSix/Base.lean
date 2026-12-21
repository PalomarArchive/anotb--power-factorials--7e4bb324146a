module

public import AllPowers.ShiftBounds
public import OAI.NumberTheory.Beal.Cyclic.PrimeSum
public import OAI.NumberTheory.Beal.Jets.Cast
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! # The six shifts in Appendix J

Each row has coordinates (±P³, Q³). Only the three small primes
can contribute nonzero minima to the height. -/

namespace Hickerson.Six

noncomputable section
set_option autoImplicit false

open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open scoped OAI.NumberTheory.Beal.Cyclic

def F (z : ℕ) : ℕ := (z - 30) * z * (z + 6) * (z + 10) * (z + 15) * (z + 30)
def N (z : ℕ) : ℕ := 7 * z^2 + 120 * z + 900
def P {K : Type*} [CommRing K] (z : ℕ) (ω : K) : K := 2 * (z : K) + 30 + ω * (z : K)
def Q {K : Type*} [CommRing K] (z : ℕ) (ω : K) : K := 2 * (z : K) + 30 - ω * (z : K)
def x {K : Type*} [Field K] (z : ℕ) (ω : K) : K := P z ω ^ 3 / Q z ω ^ 3

def row (z : ℕ) (ω : Qbar) (i : Bool) : Qbar :=
  bif i then P z ω ^ 3 else -(P z ω ^ 3)

def cap (p : Nat.Primes) : ℝ :=
  if p.val = 2 then 4 else if p.val = 3 then 3 else if p.val = 5 then 2 else 0

def penalty (p : Nat.Primes) : ℝ :=
  if p.val = 2 then 117 / 100 else if p.val = 3 then 126 / 100 else if p.val = 5 then 82 / 100 else 0

def gain (z : ℕ) (p : Nat.Primes) : ℝ :=
  47 / 100 * ((F z).factorization p.val : ℝ) - penalty p -
    (if 7 ≤ p.val ∧ p.val ∣ F z then (47 : ℝ) / 100 else 0)

def EqualData (p : Nat.Primes) (z : ℕ) (ω : PadicAlgCl p.val) : Prop :=
  ∃ a : ℝ, 0 ≤ a ∧ 2 * a ≤ cap p ∧ (∃ r : ℕ, 6 * a = (r : ℝ)) ∧
    JExact (P z ω) a (a - 1) ∧ JExact (Q z ω) a (a - 1) ∧ JExact (x z ω) 0 0

def UnequalData (p : Nat.Primes) (z : ℕ) (ω : PadicAlgCl p.val) : Prop :=
  (F z).factorization p.val = 0 ∧
  min (padVal (P z ω)) (padVal (Q z ω)) = 0 ∧
  P z ω ≠ 0 ∧ Q z ω ≠ 0 ∧
  ∃ s : ℝ, 3 ≤ |s| ∧ JExact (x z ω) s (s - 1)

theorem F_pos {z : ℕ} (hz : 30 < z) : 0 < F z := by
  have hz' : 0 < z - 30 := by omega
  unfold F
  positivity

theorem norm_formula {K : Type*} [Field K] (z : ℕ) (ω : K) (hw : ω ^ 2 = -3) :
    P z ω * Q z ω = (N z : K) := by
  unfold P Q N
  push_cast
  linear_combination - (z : K)^2 * hw

theorem difference {K : Type*} [Field K] {z : ℕ} (hz : 30 < z)
    (ω : K) (hw : ω ^ 2 = -3) :
    P z ω ^ 6 - Q z ω ^ 6 = -360 * ω * (F z : K) := by
  unfold P Q F
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub (show 30 ≤ z by omega)]
  push_cast
  generalize (z : K) = t
  have hp : ω ^ 3 = -3 * ω := by rw [pow_succ, hw]
  have hq : ω ^ 5 = 9 * ω := by rw [show 5 = 3 + 2 from rfl, pow_add, hp, hw]; ring
  ring_nf
  simp only [hp, hq]
  ring

end

end Hickerson.Six
