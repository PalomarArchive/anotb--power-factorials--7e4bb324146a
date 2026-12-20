module

public import Hickerson.TransferAnalytic
public import Hickerson.Residues
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Uniform factorization of powers of a factorial

All logarithms in this development are natural. The height conditions
below are simultaneous eventual inequalities, independent of the exponent.
-/

noncomputable section
open Real Finset Hickerson
namespace Power373

def v (p m : ℕ) : ℝ := (m.factorization p : ℝ)

def IsAdd (F : ℕ → ℝ) : Prop :=
  ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → F (a * b) = F a + F b

structure Big (n : ℕ) (H : ℝ) : Prop where
  eq : H = log n
  high : (10 : ℝ)^200 ≤ H
  large : (10 : ℝ)^100 ≤ log H
  small : (10 : ℝ)^100 * (log H)^2 ≤ H
  room : 2 * H^6 ≤ (n : ℝ)
  hn : 4 ≤ n

structure Pack (n : ℕ) (ds us : List ℕ) : Prop where
  nonempty : ds ≠ []
  lengths : ∀ d ∈ ds, 2 ≤ d ∧ 2*d ≤ n
  bounds : ∀ u ∈ us, 2 ≤ u ∧ u + 2 ≤ n
  eq : (ds.map (block n)).prod = (us.map Nat.factorial).prod

def Prefix (n : ℕ) (H : ℝ) : Prop :=
  ∀ j : ℕ, 2 ≤ j → (j : ℝ) ≤ H^4 →
    ∃ r : ℕ, r.Prime ∧ r ∣ block n j ∧ (j : ℝ) * H / 100 ≤ r

def TwoPrimes (n : ℕ) (H : ℝ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧
    H / 10000 ≤ (p : ℝ) ∧ (q : ℝ) ≤ 10^10 * H ∧
    (p : ℝ) + H / 10^12 ≤ q ∧
    p ∣ block n 2 ∧ q ∣ block n 2 ∧ v p (block n 2) = v q (block n 2)

def A (p q : ℕ) : ℝ := (1 / ((p : ℝ)-1) - 1 / ((q : ℝ)-1))⁻¹
def gap (p q x : ℕ) : ℝ := A p q * (v p x - v q x)

structure Test (n : ℕ) (H : ℝ) (F : ℕ → ℝ) (j M : ℕ) (B : ℝ) : Prop where
  add : IsAdd F
  hM : H ≤ (M : ℝ)
  Mmax : (M : ℝ) ≤ H^2
  mB : 10^6 * (M : ℝ) ≤ B
  jmin : 2 ≤ j
  jB : 10^6 * (j : ℝ) ≤ B
  Bmax : B ≤ H^3
  base : ∀ u : ℕ, 2 ≤ u → u + 2 ≤ n → 0 ≤ F u.factorial
  near : ∀ u : ℕ, M ≤ u → u + 2 ≤ n → (u : ℝ) ≤ H^4 →
    (9/10 : ℝ) * u ≤ F u.factorial
  far : ∀ u : ℕ, H^4 ≤ (u : ℝ) → u + 2 ≤ n →
    (1 - 1 / (10000 * H)) * u ≤ F u.factorial
  early : ∀ d : ℕ, 2 ≤ d → 2*d ≤ n → d < j → F (block n d) ≤ 0
  upper : ∀ d : ℕ, 2 ≤ d → 2*d ≤ n → F (block n d) ≤ d + B / 10^6

structure Tail (n : ℕ) (H : ℝ) (M : ℕ) (V : ℕ → ℝ) : Prop where
  add : IsAdd V
  nonneg : ∀ a : ℕ, 0 ≤ V a
  low : ∀ u : ℕ, u < M → V u.factorial = 0
  near : ∀ u : ℕ, 2 ≤ u → u + 2 ≤ n → (u : ℝ) ≤ H^4 →
    V u.factorial ≤ u / (100 : ℝ)
  far : ∀ u : ℕ, H^4 ≤ (u : ℝ) → u + 2 ≤ n →
    V u.factorial ≤ (1 - 1 / (100 * H)) * u
  lower : ∀ d : ℕ, 2 ≤ d → 2*d ≤ n →
    (d : ℝ) + d / (10 * H) - 4 * M ≤ V (block n d)

structure Sep (n j M : ℕ) (D : ℕ → ℝ) : Prop where
  add : IsAdd D
  fac : ∀ u : ℕ, 2 ≤ u → u + 2 ≤ n → 0 ≤ D u.factorial
  facPos : ∀ u : ℕ, 2 ≤ u → u + 2 ≤ n → M ≤ u → 0 < D u.factorial
  blk : ∀ d : ℕ, 2 ≤ d → 2*d ≤ n → D (block n d) ≤ 0
  blkNeg : ∀ d : ℕ, 2 ≤ d → 2*d ≤ n → j ≤ d → D (block n d) < 0

end Power373
