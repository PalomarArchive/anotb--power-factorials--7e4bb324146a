module

public import Power373.Base

@[expose] public section

/-! # Two lists of factorials separated by at least two indices -/

noncomputable section
open Real Finset Hickerson Power373
namespace Separated

variable {n : ℕ} {H : ℝ}

/-- The block ending at k with d entries contains n-1 and n. -/
structure Span (n k d : ℕ) : Prop where
  left : n ≤ k
  right : k < 2 * n
  two : 2 ≤ d
  length : 2*d ≤ k
  middle : k+2 ≤ n+d

def val (t : ℕ × ℕ) := block t.1 t.2

structure Product (n : ℕ) (ds : List (ℕ × ℕ)) (us : List ℕ) : Prop where
  nonempty : ds ≠ []
  spans : ∀ t ∈ ds, Span n t.1 t.2
  bounds : ∀ u ∈ us, 2 ≤ u ∧ u + 2 ≤ n
  eq : (ds.map val).prod = (us.map Nat.factorial).prod

def Cover (n j r s : ℕ) : Prop :=
  ∀ k d : ℕ, Span n k d → j ≤ d → r ∣ block k d ∨ s ∣ block k d

def Windows (n : ℕ) (H : ℝ) : Prop :=
  ∀ j : ℕ, 10 ≤ j → (j : ℝ) ≤ H^4 →
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧
      (j : ℝ) * H / 300 ≤ r ∧ (j : ℝ) * H / 300 ≤ s ∧ Cover n j r s

structure Wide (n : ℕ) (H : ℝ) (F : ℕ → ℝ) (j M : ℕ) (B : ℝ)
    : Prop extends Test n H F j M B where
  tiny : 10^8 * (M : ℝ) ≤ B
  start : ∀ k d : ℕ, Span n k d → d < j → F (block k d) ≤ 0
  bound : ∀ k d : ℕ, Span n k d → F (block k d) ≤ d + B / 10^7

structure WideTail (n : ℕ) (H : ℝ) (M : ℕ) (V : ℕ → ℝ)
    : Prop extends Tail n H M V where
  bound : ∀ k d : ℕ, Span n k d → (d : ℝ) + d / (10 * H) - 4 * M ≤ V (block k d)

structure Separation (n j M : ℕ) (G : ℕ → ℝ) : Prop where
  add : IsAdd G
  fac : ∀ u : ℕ, 2 ≤ u → u + 2 ≤ n → 0 ≤ G u.factorial
  facPos : ∀ u : ℕ, 2 ≤ u → u + 2 ≤ n → M ≤ u → 0 < G u.factorial
  blk : ∀ k d : ℕ, Span n k d → G (block k d) ≤ 0
  blkNeg : ∀ k d : ℕ, Span n k d → j ≤ d → G (block k d) < 0

end Separated
