module

public import ShiftPair.Coprime

@[expose] public section

/-! Uniform consequences of (P) for inputs up to n and a multiple of their product. -/

namespace Hickerson.ShiftPair
noncomputable section
set_option autoImplicit false

open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

/-- Product of the distinct prime divisors. -/
def radical (W : ℕ) : ℕ := ∏ p ∈ W.primeFactors, p

theorem log_radical (W : ℕ) :
    log (radical W) = ∑ p ∈ W.primeFactors, log p := by
  rw [radical, Nat.cast_prod, Real.log_prod]
  intro p hp
  exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero

private theorem loss_le (k : ℕ) : loss k ≤ 1304 := by
  unfold loss
  split
  · decide
  · exact Nat.sub_le _ _

theorem pairLoss_le {W B : ℕ} (hd : W ∣ B) (hB : B ≠ 0) :
    pairLoss W ≤ 1304 / 1000 * log (radical B) := by
  rw [log_radical, Finset.mul_sum]
  let S := W.primeFactors.filter (fun p => 5 ≤ p)
  calc
    pairLoss W ≤ ∑ p ∈ S, (1304 : ℝ) / 1000 * log p := by
      refine Finset.sum_le_sum ?_
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have ha : (loss (padicValNat p W) : ℝ) ≤ 1304 := by exact_mod_cast loss_le _
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ha (by norm_num))
        (Real.log_nonneg (by exact_mod_cast hpr.one_le))
    _ ≤ ∑ p ∈ B.primeFactors, (1304 : ℝ) / 1000 * log p := by
      have sub : S ⊆ B.primeFactors :=
        (Finset.filter_subset _ _).trans (Nat.primeFactors_mono hd hB)
      refine Finset.sum_le_sum_of_subset_of_nonneg sub ?_
      intro p hp _
      have hpr := Nat.prime_of_mem_primeFactors hp
      exact mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hpr.one_le))

theorem height_le {N C n : ℕ} {H : ℝ}
    (hC : 0 < C) (hNn : N ≤ n) (hCn : C ≤ n)
    (hH : 27 ≤ H) (hn : log n ≤ H) :
    height N C ≤ H / 3 + log 2 := by
  have hc : 0 < (C : ℝ) := by exact_mod_cast hC
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hC.trans_le hCn
  have h₁ : (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hNn) (by norm_num)
  have h₂ : (C : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow hc.le (by exact_mod_cast hCn) (by norm_num)
  have hsum : (N : ℝ) ^ (1 / 3 : ℝ) + (C : ℝ) ^ (1 / 3 : ℝ) ≤
      (n : ℝ) ^ (1 / 3 : ℝ) * 2 := by linarith only [h₁, h₂]
  have hlog : 0 ≤ log 2 := log_nonneg (by norm_num)
  refine max_le (by linarith only [hH, hlog]) ((log_le_log (by positivity) hsum).trans ?_)
  rw [log_mul (by positivity) (by norm_num), log_rpow hn']
  linarith only [hn]

theorem offset_constant :
    2 * spectralConstant + 6 * log 2 + 3 * log 3 < 10.839 := by
  unfold spectralConstant
  beal_num

/-- The version of (P) needed after removing the gcd of two shifted inputs. -/
theorem reduced_of_global (global : Global Shape.Local) {U V B n : ℕ} {H : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hne : U ≠ V) (cop : Nat.Coprime U V)
    (hd : U * V ∣ B) (hB : B ≠ 0) (hUn : U ≤ n) (hVn : V ≤ n)
    (hH : 27 ≤ H) (hn : log n ≤ H) :
    47 / 100 * log ((U * V : ℕ) : ℝ) ≤
      2 / 3 * H + 12 + 2 * log ((U : ℤ) - V).natAbs + 1304 / 1000 * log (radical B) := by
  have hc : 0 < ((U : ℤ) - V).natAbs := by omega
  have hcn : ((U : ℤ) - V).natAbs ≤ n := by omega
  have bound := coprime_of_global global U V hU hV hne cop
  dsimp only at bound
  linarith only [bound, height_le hc hUn hcn hH hn, height_le hc hVn hcn hH hn,
    pairLoss_le hd hB, offset_constant]

end
end Hickerson.ShiftPair
