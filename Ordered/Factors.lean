module

public import Ordered.Base
public import Mathlib.NumberTheory.Primorial

@[expose] public section

/-! # Small prime counts and factorial valuations

The primorial estimate controls the total logarithmic mass and, after
splitting at the square root, the prime count. Legendre's formula bounds
the truncation error by twice the logarithm of the index per prime.
-/

noncomputable section
open Real Finset Power373 Power373.TailLog
namespace Ordered

/-- The logarithmic mass of the primes through P is at most 4P. -/
theorem theta_le (P : ℕ) : theta P ≤ 4 * P := by
  have hlog : theta P = log (primorial P : ℝ) := by
    change (∑ p ∈ smallPrimes (P+1), log p) =
      log ((∏ p ∈ smallPrimes (P+1), p : ℕ) : ℝ)
    rw [Nat.cast_prod, Real.log_prod]
    exact fun p hm => Nat.cast_ne_zero.mpr (small_mem.mp hm).2.ne_zero
  have hu : (primorial P : ℝ) ≤ (4 : ℝ)^P := by exact_mod_cast primorial_le_four_pow P
  have h := Real.log_le_log (Nat.cast_pos.mpr (primorial_pos P)) hu
  rw [Real.log_pow] at h
  rw [hlog, mul_comm (4 : ℝ)]
  exact h.trans (mul_le_mul_of_nonneg_left (Real.log_le_self (by norm_num)) (Nat.cast_nonneg _))

/-- The primes above √P each contribute at least half of log P to theta.
The remaining primes contribute at most √P log P to the left side. -/
theorem prime_count {P : ℕ} (hp : 2 ≤ P) :
    ((smallPrimes (P+1)).card : ℝ) * log P ≤ 10 * P := by
  let r := √(P : ℝ)
  let t := (smallPrimes (P+1)).filter (fun p : ℕ => (p : ℝ) ≤ r)
  have hP : (0 : ℝ) < P := Nat.cast_pos.mpr (by omega)
  have hr : 0 < r := Real.sqrt_pos.mpr hP
  have hlog : log r = log P / 2 := Real.log_sqrt hP.le
  have hsquare : r^2 = P := Real.sq_sqrt hP.le
  have ht : t ⊆ Icc 1 ⌊r⌋₊ := by
    intro p h
    obtain ⟨hm, hle⟩ := mem_filter.mp h
    exact mem_Icc.mpr ⟨(small_mem.mp hm).2.one_le, Nat.le_floor hle⟩
  have hc : (t.card : ℝ) ≤ r := by
    have h := card_le_card ht
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le hr.le)
  have hsmall : (t.card : ℝ) * log P ≤ 2 * P := by
    have hlog' : log P ≤ 2 * r := by linarith only [hlog, Real.log_le_self hr.le]
    calc
      _ ≤ r * (2 * r) := mul_le_mul hc hlog' (Real.log_natCast_nonneg P) hr.le
      _ = 2 * P := by rw [← hsquare]; ring
  calc
    _ = ∑ _p ∈ smallPrimes (P+1), log P := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ smallPrimes (P+1),
          (2 * log p + if (p : ℝ) ≤ r then log P else 0) := by
      refine sum_le_sum fun p _ => ?_
      split
      · exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (Real.log_natCast_nonneg p))
      next h =>
        have hl := Real.log_le_log hr (le_of_not_ge h)
        linarith only [hlog, hl]
    _ = 2 * theta P + (t.card : ℝ) * log P := by
      rw [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul, theta]
    _ ≤ 10 * P := by linarith only [theta_le P, hsmall]

/-- Truncating the small-prime mean at the factorial index costs at most
two logarithms per prime. -/
theorem paid_fac {u P : ℕ} (hu : 2 ≤ u) (hp : 2 ≤ P) (hle : P ≤ u) :
    0 ≤ (u : ℝ) * rate (P+1) - paid (P+1) u.factorial ∧
    (u : ℝ) * rate (P+1) - paid (P+1) u.factorial ≤
       2 * ((smallPrimes (P+1)).card : ℝ) * log u := by
  have hP : (0 : ℝ) < P := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) hp)
  have hPu := Real.log_le_log hP (Nat.cast_le.mpr hle)
  have one (p : ℕ) (hm : p ∈ smallPrimes (P+1)) :
      0 ≤ (u : ℝ) * (log p / ((p : ℝ)-1)) - v p u.factorial * log p ∧
      (u : ℝ) * (log p / ((p : ℝ)-1)) - v p u.factorial * log p ≤ 2 * log u := by
    obtain ⟨hlt, hpr⟩ := small_mem.mp hm
    have hl := prime_log_pos hpr
    have hpu := (Real.log_le_log (Nat.cast_pos.mpr hpr.pos)
      (Nat.cast_le.mpr (Nat.le_of_lt_succ hlt))).trans hPu
    rw [← mul_div_assoc, ← div_mul_eq_mul_div]
    constructor
    · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (v_fac_upper hpr u) hl.le)
    · have hv := mul_le_mul_of_nonneg_right
        (v_fac_lower hpr ((by decide : 1 ≤ 2).trans hu)) hl.le
      rw [sub_mul, add_mul, one_mul, div_mul_cancel₀ _ hl.ne'] at hv
      linarith only [hv, hpu]
  rw [rate, paid, mul_sum, ← sum_sub_distrib]
  refine ⟨sum_nonneg (fun p hm => (one p hm).1), ?_⟩
  refine (sum_le_sum (fun p hm => (one p hm).2)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- At u = P the truncated factorial mass is exactly log(P!). -/
theorem rate_bounds {P : ℕ} (hp : 2 ≤ P) :
    log P - 1 ≤ rate (P+1) ∧ rate (P+1) ≤ log P + 20 := by
  obtain ⟨hlo, hhi⟩ := paid_fac hp hp le_rfl
  rw [paid_factorial (Nat.lt_succ_self P)] at hlo hhi
  have hP : (0 : ℝ) < P := Nat.cast_pos.mpr (by omega)
  have hf : (0 : ℝ) < P.factorial := Nat.cast_pos.mpr P.factorial_pos
  have lower := Real.log_le_log (by positivity) (Real.pow_div_factorial_le_exp P hP.le P)
  rw [Real.log_div (by positivity) hf.ne', Real.log_pow, Real.log_exp] at lower
  have upper := Real.log_le_log hf
    (show (P.factorial : ℝ) ≤ (P : ℝ)^P by exact_mod_cast Nat.factorial_le_pow P)
  rw [Real.log_pow] at upper
  constructor
  · apply le_of_mul_le_mul_left _ hP
    linarith only [hlo, lower]
  · apply le_of_mul_le_mul_left _ hP
    linarith only [hhi, upper, prime_count hp]

end Ordered
