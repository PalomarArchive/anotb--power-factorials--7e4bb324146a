module

public import Hickerson.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
An elementary lower bound on the mean of the two active scores, after
subtracting the loss from the opposite orientation. Everything in this
file is independent of the spectral inequality.
-/

namespace Hickerson.PairEst

noncomputable section

/-- A rational lower proxy for the active score at depth parameters c and c−1. -/
def lowScore (c : ℝ) : ℝ :=
  (794 : ℝ) / 625 * Real.sqrt ((c - 1) * (2 * c - (c - 1))) - (4 : ℝ) / 5 * c

/-- The squared lower-bound test propagates from k to every c ≥ k. -/
theorem lower {c k e : ℝ} (h₀ : 1 ≤ k) (h : k ≤ c) (he : 0 ≤ e)
    (sq : ((127 : ℝ) / 100 * k - e) ^ 2 ≤ (794 / 625) ^ 2 * ((k - 1) * (k + 1))) :
    47 / 100 * c - e ≤ lowScore c := by
  have tr := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ ((794 / 625 : ℝ) ^ 2 - (127 / 100) ^ 2) * (c + k) + 2 * (127 / 100) * e by
      linarith only [h₀, h, he])
  have key : ((127 / 100 * c - e) / (794 / 625)) ^ 2 ≤ (c - 1) * (2 * c - (c - 1)) := by
    rw [div_pow, div_le_iff₀ (by norm_num : (0 : ℝ) < (794 / 625) ^ 2)]
    linarith only [tr, sq]
  have hs := Real.le_sqrt_of_sq_le key
  unfold lowScore
  linarith only [hs]

theorem wild_lower {c : ℝ} (h : 3 / 2 ≤ c) :
    47 / 100 * c - 1 / 2 ≤ lowScore c :=
  lower (by norm_num) h (by norm_num) (by norm_num)

private theorem tame_gate {n j t : ℕ} (hj : 2 ≤ j) (hj' : j ≤ n) (ht : loss n = t)
    (h : let e := (t : ℝ) / 1000 + min 0 ((j : ℝ) / 6 - 1)
         0 ≤ e ∧ ((127 : ℝ) / 100 * j - e) ^ 2 ≤
           (794 / 625) ^ 2 * (((j : ℝ) - 1) * (j + 1))) :
    (47 / 100 : ℝ) * n - (loss n : ℝ) / 1000 ≤ lowScore n + min 0 ((n : ℝ) / 6 - 1) := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj'
  have hmono : min 0 ((j : ℝ) / 6 - 1) ≤ min 0 ((n : ℝ) / 6 - 1) :=
    min_le_min le_rfl (by linarith only [hjn])
  rw [ht]
  linarith only [lower hj1 hjn h.1 h.2, hmono]

theorem tame (n : ℕ) (hn : 2 ≤ n) :
    (47 / 100 : ℝ) * n - (loss n : ℝ) / 1000 ≤ lowScore n + min 0 ((n : ℝ) / 6 - 1) := by
  by_cases h40 : 40 ≤ n
  · exact tame_gate (j := 40) (t := 0) (by decide) h40
      (by simp (disch := omega) [loss, rebates, ite_eq_left]) (by norm_num [min_def])
  by_cases h30 : 30 ≤ n
  · exact tame_gate (j := 30) (t := 10) (by decide) h30
      (by simp (disch := omega) [loss, rebates, ite_eq_left, ite_eq_right]) (by norm_num [min_def])
  by_cases h20 : 20 ≤ n
  · exact tame_gate (j := 20) (t := 24) (by decide) h20
      (by simp (disch := omega) [loss, rebates, ite_eq_left, ite_eq_right]) (by norm_num [min_def])
  by_cases h10 : 10 ≤ n
  · exact tame_gate (j := 10) (t := 60) (by decide) h10
      (by simp (disch := omega) [loss, rebates, ite_eq_left, ite_eq_right]) (by norm_num [min_def])
  by_cases h8 : 8 ≤ n
  · exact tame_gate (j := 8) (t := 77) (by decide) h8
      (by simp (disch := omega) [loss, rebates, ite_eq_left, ite_eq_right]) (by norm_num [min_def])
  by_cases h6 : 6 ≤ n
  · exact tame_gate (j := 6) (t := 105) (by decide) h6
      (by simp (disch := omega) [loss, rebates, ite_eq_left, ite_eq_right]) (by norm_num [min_def])
  by_cases h5 : 5 ≤ n
  · exact tame_gate (j := 5) (t := 294) (by decide) h5
      (by simp (disch := omega) [loss, rebates, ite_eq_left, ite_eq_right]) (by norm_num [min_def])
  by_cases h4 : 4 ≤ n
  · exact tame_gate (j := 4) (t := 494) (by decide) h4
      (by simp (disch := omega) [loss, rebates, ite_eq_left, ite_eq_right]) (by norm_num [min_def])
  by_cases h3 : 3 ≤ n
  · exact tame_gate (j := 3) (t := 717) (by decide) h3
      (by simp (disch := omega) [loss, rebates, ite_eq_left, ite_eq_right]) (by norm_num [min_def])
  exact tame_gate (j := 2) (t := 1007) (by decide) hn
      (by simp (disch := omega) [loss, rebates, ite_eq_left, ite_eq_right]) (by norm_num [min_def])

end

end Hickerson.PairEst
