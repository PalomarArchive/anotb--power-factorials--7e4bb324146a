module

public import Separated.Base
public import Power373.Tail

@[expose] public section

/-! # A common scale for blocks with different upper endpoints

For a block ending at k, the logarithmic main term uses log k ≥ H.
The exceptional term for each small prime costs at most log k ≤ 2H.
The scale is at least H/2, so the total normalized cost is at most 4M.
-/

noncomputable section
open Real Finset Hickerson Power373 Power373.TailLog
namespace Separated

variable {n M k d : ℕ} {H : ℝ}

private lemma span_log (h : Big n H) (s : Span n k d) :
    H ≤ log k ∧ log k ≤ 2 * H := by
  have hn : 2 ≤ n := le_trans (by decide) h.hn
  have hk : 2 ≤ k := hn.trans s.left
  have hkn : k ≤ n ^ 2 := by
    rw [sq]
    exact s.right.le.trans (Nat.mul_le_mul_right n hn)
  rw [h.eq]
  refine ⟨Real.log_le_log (by positivity) (Nat.cast_le.mpr s.left), ?_⟩
  have hu := Real.log_le_log (by positivity : 0 < (k : ℝ))
    (by exact_mod_cast hkn : (k : ℝ) ≤ (n : ℝ) ^ 2)
  rwa [Real.log_pow, Nat.cast_ofNat] at hu

private lemma paid_span_upper (h : Big n H) (s : Span n k d) (M : ℕ) :
    paid M (block k d) ≤ (d : ℝ) * rate M + M * (2 * H) := by
  have hH : 0 ≤ H := by linarith only [h.high]
  calc
    paid M (block k d) ≤ ∑ p ∈ smallPrimes M,
        ((d : ℝ) * (log p / ((p : ℝ) - 1)) + 2 * H) := by
      refine sum_le_sum fun p hp => ?_
      have hpr := (small_mem.mp hp).2
      have hv := mul_le_mul_of_nonneg_right (v_block_upper hpr s.two s.length)
        (prime_log_pos hpr).le
      rw [add_mul, div_mul_cancel₀ _ (prime_log_pos hpr).ne'] at hv
      rw [← mul_div_assoc, ← div_mul_eq_mul_div]
      exact hv.trans (add_le_add_right (span_log h s).2 _)
    _ = (d : ℝ) * rate M + (smallPrimes M).card * (2 * H) := by
      rw [rate, mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right (card_small M) (by positivity)) _

private lemma value_span_lower (h : Big n H) (hm : H ≤ (M : ℝ)) (hm' : (M : ℝ) ≤ H^2)
    (s : Span n k d) :
    (d : ℝ) + d / (10 * H) - 4 * M ≤ value M H (block k d) := by
  have hH : 0 < H := by linarith only [h.high]
  have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  have hlog : (d : ℝ) * (H - 1 / 2) ≤ log (block k d) :=
    (mul_le_mul_of_nonneg_left (sub_le_sub (span_log h s).1 le_rfl) hd).trans
      (log_block_lower s.two s.length)
  have hg : (d : ℝ) / (10 * H) * scale M H ≤ (d : ℝ) / 10 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (scale_upper M H) hd]
  have hscale : scale M H = H - rate M - 3/5 := rfl
  apply (le_div_iff₀ (scale_pos h hm hm')).mpr
  linarith only [hlog, paid_span_upper h s M, hg,
    mul_le_mul_of_nonneg_left (scale_lower h hm hm') (Nat.cast_nonneg M),
    congrArg (fun t : ℝ => (d : ℝ) * t) hscale]

theorem wide_tail (h : Big n H) (M : ℕ) (hm : H ≤ (M : ℝ)) (hm' : (M : ℝ) ≤ H^2) :
    ∃ V, WideTail n H M V := by
  refine ⟨value M H, ⟨value_add M H, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro a
    exact div_nonneg (sub_nonneg.mpr (paid_le_log M a)) (scale_pos h hm hm').le
  · intro u hu
    rw [value, paid_factorial hu, sub_self, zero_div]
  · exact fun _ hu _ hu' => value_near h hm hm' hu hu'
  · exact fun _ hu hu' => value_far h hm hm' hu hu'
  · exact fun _ hd hn => value_lower h hm hm' hd hn
  · exact fun _ _ s => value_span_lower h hm hm' s

end Separated
