module

public import Power373.TailLog
public import Power373.ValuationFactorial

@[expose] public section

/-! # Normalizing the high-prime contribution

We choose the denominator between the logarithmic margins for factorials
and for descending blocks. The factorial estimate has enough slack to pay
the accumulated errors from Legendre's formula.
-/

noncomputable section
open Real Finset Hickerson
namespace Power373.TailLog

variable {n M : ℕ} {H : ℝ}

def scale (M : ℕ) (H : ℝ) : ℝ := H - rate M - 3/5

def value (M : ℕ) (H : ℝ) (a : ℕ) : ℝ := (log a - paid M a) / scale M H

lemma scale_upper (M : ℕ) (H : ℝ) : scale M H ≤ H := by
  unfold scale
  linarith only [rate_nonneg M]

lemma height_room (h : Big n H) : 10000 * (log H)^2 ≤ H ∧ 10000 * log H ≤ H := by
  have h₁ : 1 ≤ log H := by linarith only [h.large]
  have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ log H by linarith)
  constructor <;> linarith only [h.small, h₂, sq_nonneg (log H)]

lemma log_M (h : Big n H) (hm : H ≤ (M : ℝ)) (hm' : (M : ℝ) ≤ H^2) :
    0 ≤ log M ∧ log M ≤ 2 * log H := by
  have hM : 1 ≤ (M : ℝ) := by linarith only [h.high,hm]
  refine ⟨Real.log_nonneg hM, ?_⟩
  have hlog := Real.log_le_log (by linarith : 0 < (M : ℝ)) hm'
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  exact hlog

lemma scale_lower (h : Big n H) (hm : H ≤ (M : ℝ)) (hm' : (M : ℝ) ≤ H^2) :
    H/2 ≤ scale M H := by
  have hM : 1 ≤ M := by
    exact_mod_cast (show 1 ≤ (M : ℝ) by linarith only [h.high,hm])
  obtain ⟨h₁,h₂⟩ := log_M h hm hm'
  have hr := (rate_le M hM).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁ h₂ 2) (by norm_num))
  unfold scale
  linarith only [hr, h.high, (height_room h).1]

lemma scale_pos (h : Big n H) (hm : H ≤ (M : ℝ)) (hm' : (M : ℝ) ≤ H^2) :
    0 < scale M H := by
  linarith only [h.high, scale_lower h hm hm']

lemma value_add (M : ℕ) (H : ℝ) : IsAdd (value M H) := by
  intro a b ha hb
  have he : paid M (a*b) = paid M a + paid M b := by
    unfold paid
    simp only [v_add _ a b ha hb, add_mul, sum_add_distrib]
  unfold value
  rw [he, Nat.cast_mul, Real.log_mul (by exact_mod_cast ha) (by exact_mod_cast hb)]
  ring

lemma value_near (h : Big n H) (hm : H ≤ (M : ℝ)) (hm' : (M : ℝ) ≤ H^2)
    {u : ℕ} (hu : 2 ≤ u) (hu' : (u : ℝ) ≤ H^4) :
    value M H u.factorial ≤ u / (100 : ℝ) := by
  have hf : 0 < (u.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos u
  have hu₀ : 0 < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  have hf' := Real.log_le_log hf (by exact_mod_cast Nat.factorial_le_pow u :
    (u.factorial : ℝ) ≤ (u : ℝ)^u)
  rw [Real.log_pow] at hf'
  have hlog := Real.log_le_log hu₀ hu'
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  have hlog' : log u ≤ scale M H / 100 := by
    linarith only [hlog, (height_room h).2, scale_lower h hm hm', h.high]
  apply (div_le_iff₀ (scale_pos h hm hm')).mpr
  linarith only [hf', paid_nonneg M u.factorial, mul_le_mul_of_nonneg_left hlog' hu₀.le]

lemma paid_fact_lower (h : Big n H) (hm : H ≤ (M : ℝ)) (hm' : (M : ℝ) ≤ H^2)
    {u : ℕ} (hu : 1 ≤ u) (hu' : u + 2 ≤ n) :
    (u : ℝ) * rate M - M * (2 * H) ≤ paid M u.factorial := by
  have hH : 0 ≤ H := by linarith only [h.high]
  have hulog : log u ≤ H := by
    rw [h.eq]
    exact Real.log_le_log (by positivity) (by exact_mod_cast (show u ≤ n by omega))
  have hMlog : log M ≤ H := by
    linarith only [(log_M h hm hm').2, (height_room h).2, hH]
  calc
    _ ≤ (u : ℝ) * rate M - (smallPrimes M).card * (2 * H) :=
      sub_le_sub_left (mul_le_mul_of_nonneg_right (card_small M) (by positivity)) _
    _ = ∑ p ∈ smallPrimes M, ((u : ℝ) * (log p / ((p : ℝ)-1)) - 2 * H) := by
      rw [rate, mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hlt,hpr⟩ := small_mem.mp hp
      have hp₀ : 0 < (p : ℝ) := by exact_mod_cast hpr.pos
      have hplog := (Real.log_le_log hp₀ (by exact_mod_cast hlt.le : (p : ℝ) ≤ M)).trans hMlog
      have hval := mul_le_mul_of_nonneg_right (v_fac_lower hpr hu) (prime_log_pos hpr).le
      rw [sub_mul, add_mul, one_mul, div_mul_cancel₀ _ (prime_log_pos hpr).ne'] at hval
      rw [← mul_div_assoc, ← div_mul_eq_mul_div]
      linarith only [hval,hplog,hulog]

lemma value_far (h : Big n H) (hm : H ≤ (M : ℝ)) (hm' : (M : ℝ) ≤ H^2)
    {u : ℕ} (hu : H^4 ≤ (u : ℝ)) (hu' : u + 2 ≤ n) :
    value M H u.factorial ≤ (1 - 1 / (100 * H)) * u := by
  have hH : 1000 ≤ H := by linarith only [h.high]
  have hH' : 0 < H := by linarith only [hH]
  have hu₀ : 1 ≤ u := by
    have ht : 1 ≤ H^4 := one_le_pow₀ (by linarith : 1 ≤ H)
    exact_mod_cast ht.trans hu
  have herror : (M : ℝ) * (2 * H) ≤ (u : ℝ) / 100 := by
    have ht := mul_le_mul_of_nonneg_right hm' hH'.le
    have ht' := mul_le_mul_of_nonneg_right hH (show 0 ≤ H^3 by positivity)
    linarith only [hu,ht,ht', show 0 ≤ H^3 by positivity]
  have hfactorial := log_factorial_upper hu'
  rw [← h.eq] at hfactorial
  have hcost : 1 / (100 * H) * scale M H ≤ 1/100 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [scale_upper M H]
  have hscale : scale M H = H - rate M - 3/5 := rfl
  apply (div_le_iff₀ (scale_pos h hm hm')).mpr
  have hpos : 0 ≤ (u : ℝ) := Nat.cast_nonneg _
  have hlog : (62 : ℝ)/100 ≤ log 2 := by linarith only [Real.log_two_gt_d9]
  linarith only [hfactorial, paid_fact_lower h hm hm' hu₀ hu', herror,
    mul_le_mul_of_nonneg_right hcost hpos, mul_le_mul_of_nonneg_right hlog hpos,
    congrArg (fun t : ℝ => (u : ℝ) * t) hscale]

end Power373.TailLog
