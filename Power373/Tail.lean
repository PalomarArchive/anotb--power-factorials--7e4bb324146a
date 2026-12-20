module

public import Power373.TailFac
public import Power373.Valuation

@[expose] public section

/-! # A single additive test for the high-prime part

After division by the common scale the low-prime error on a block
costs at most twice the cutoff. The logarithmic gain supplies the
remaining positive term in the block estimate.
-/

noncomputable section
open Real Finset Hickerson
namespace Power373

variable {n M : ℕ} {H : ℝ}

namespace TailLog

lemma paid_block_upper (h : Big n H) (M : ℕ) {d : ℕ} (hd : 2 ≤ d) (hn : 2*d ≤ n) :
    paid M (block n d) ≤ (d : ℝ) * rate M + M * H := by
  have hH : 0 ≤ H := by linarith only [h.high]
  calc
    paid M (block n d) ≤ ∑ p ∈ smallPrimes M, ((d : ℝ) * (log p / ((p : ℝ)-1)) + H) := by
      refine sum_le_sum fun p hp => ?_
      have hpr := (small_mem.mp hp).2
      have hv := mul_le_mul_of_nonneg_right (v_block_upper hpr hd hn) (prime_log_pos hpr).le
      rw [add_mul, div_mul_cancel₀ _ (prime_log_pos hpr).ne'] at hv
      rw [← mul_div_assoc, ← div_mul_eq_mul_div, h.eq]
      exact hv
    _ = (d : ℝ) * rate M + (smallPrimes M).card * H := by
      rw [rate, mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right (card_small M) hH) _

lemma value_lower (h : Big n H) (hm : H ≤ (M : ℝ)) (hm' : (M : ℝ) ≤ H^2)
    {d : ℕ} (hd : 2 ≤ d) (hn : 2*d ≤ n) :
    (d : ℝ) + d / (10 * H) - 4 * M ≤ value M H (block n d) := by
  have hH : 0 < H := by linarith only [h.high]
  have hlog := log_block_lower hd hn
  rw [← h.eq] at hlog
  have hd₀ : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  have hM₀ : 0 ≤ (M : ℝ) := Nat.cast_nonneg _
  have hg : (d : ℝ) / (10 * H) * scale M H ≤ (d : ℝ) / 10 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (scale_upper M H) hd₀]
  have hscale : scale M H = H - rate M - 3/5 := rfl
  apply (le_div_iff₀ (scale_pos h hm hm')).mpr
  linarith only [hlog, paid_block_upper h M hd hn, hg,
    mul_le_mul_of_nonneg_left (scale_lower h hm hm') hM₀, mul_nonneg hM₀ hH.le,
    congrArg (fun t : ℝ => (d : ℝ) * t) hscale]

end TailLog

open TailLog in
theorem tail_exists (h : Big n H) (M : ℕ) (hm : H ≤ (M : ℝ)) (hm' : (M : ℝ) ≤ H^2) :
    ∃ V, Tail n H M V := by
  refine ⟨value M H, value_add M H, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    exact div_nonneg (sub_nonneg.mpr (paid_le_log M a)) (scale_pos h hm hm').le
  · intro u hu
    rw [value, paid_factorial hu, sub_self, zero_div]
  · intro u hu _ hu'
    exact value_near h hm hm' hu hu'
  · intro u hu hu'
    exact value_far h hm hm' hu hu'
  · intro d hd hn
    exact value_lower h hm hm' hd hn

end Power373
