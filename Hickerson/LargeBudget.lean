module

public import Hickerson.ThetaTable

@[expose] public section

namespace Hickerson.Large

open Finset

def accum (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => accum d i + (d-1)/i * (fastT i - fastT (i-1))

private theorem accum_eq (d i : ℕ) (hi : i ≤ 4096) :
    accum d i = ∑ p ∈ (range i).filter (fun p => 5 ≤ p ∧ p.Prime),
      (d-1)/p * wt p := by
  induction i with
  | zero => simp [accum]
  | succ i ih =>
    rw [accum, ih (by omega), sum_filter, sum_filter, sum_range_succ]
    congr 1
    rw [← T_eq_fastT i (by omega), ← T_eq_fastT (i-1) (by omega)]
    cases i with
    | zero => simp
    | succ j =>
      rw [Nat.succ_sub_one, T_succ j]
      split <;> simp

def fastBudget (a b d : ℕ) : ℕ :=
  let amount := 15 * (s d / 2) * 1000 * 256 + 1304 * (fastT b + accum d d) -
    (rebates.map (fun t => t.2 * (fastT (a / t.1) - fastT (d - 1)))).sum
  2 + 3 * amount / (410 * 256 * s d)

theorem fastBudget_eq {a b d : ℕ} (ha : a ≤ 4096) (hb : b ≤ 4096) (hd : d ≤ 4096) :
    fastBudget a b d = budget a b d := by
  have eq : (fun t : ℕ × ℕ => t.2 * (fastT (a / t.1) - fastT (d - 1))) =
      (fun t : ℕ × ℕ => t.2 * (T (a / t.1) - T (d - 1))) := by
    funext t
    rw [T_eq_fastT (a / t.1) ((Nat.div_le_self _ _).trans ha), T_eq_fastT (d-1) (by omega)]
  simp only [fastBudget, budget, cost, eq, ← T_eq_fastT b hb, accum_eq d d hd, reps]

def checkBudget (a b lo hi B : ℕ) : Bool :=
  Theta.check (fun i => decide (fastBudget a b (lo+i) ≤ B)) (hi+1-lo)

theorem checkBudget_sound {n d m a b lo hi B : ℕ}
    (h : Admissible n d m) (hlo : lo ≤ d) (hhi : d ≤ hi)
    (hmin : 128 ≤ a) (ha : a ≤ m) (hb : m ≤ b) (hend : b ≤ 4096)
    (hd : hi ≤ 4096) (hc : checkBudget a b lo hi B = true) : n < 2^B := by
  have hu := Theta.check_sound hc (d-lo) (by omega)
  simp only [decide_eq_true_eq, Nat.add_sub_of_le hlo,
    fastBudget_eq (show a ≤ 4096 by omega) hend (show d ≤ 4096 by omega)] at hu
  exact (h a b hmin ha hb).2.trans_le (Nat.pow_le_pow_right (by decide) hu)

example : checkBudget 128 130 2 2 622 = true := by decide +kernel
example : checkBudget 3901 4095 2 2 20247 = true := by decide +kernel
example : checkBudget 128 148 5 12 286 = true := by decide +kernel

end Hickerson.Large
