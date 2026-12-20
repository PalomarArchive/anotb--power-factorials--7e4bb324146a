module

public import Power373.Base
public import Mathlib.Data.Nat.Prime.Factorial

@[expose] public section

/-! # Logarithmic estimates for the high-prime part

The two product estimates use the same tangent inequality for the logarithm.
The small-prime rate is bounded by a telescoping sum of logarithmic increments.
-/

noncomputable section
open Real Finset Hickerson
namespace Power373.TailLog

variable {n M : ℕ} {H : ℝ}

def smallPrimes (M : ℕ) : Finset ℕ := (range M).filter Nat.Prime

def rate (M : ℕ) : ℝ :=
  ∑ p ∈ smallPrimes M, log p / ((p : ℝ) - 1)

def paid (M a : ℕ) : ℝ :=
  ∑ p ∈ smallPrimes M, v p a * log p

lemma small_mem {p : ℕ} : p ∈ smallPrimes M ↔ p < M ∧ p.Prime := by
  simp [smallPrimes]

lemma card_small (M : ℕ) : ((smallPrimes M).card : ℝ) ≤ M := by
  have h := card_le_card (filter_subset Nat.Prime (range M))
  rw [card_range] at h
  exact_mod_cast h

lemma prime_log_pos {p : ℕ} (hp : p.Prime) : 0 < log p :=
  Real.log_pos (by exact_mod_cast hp.one_lt)

lemma paid_nonneg (M a : ℕ) : 0 ≤ paid M a := by
  exact sum_nonneg fun p hp =>
    mul_nonneg (Nat.cast_nonneg _) (prime_log_pos (small_mem.mp hp).2).le

private lemma unpaid_zero {p a : ℕ} (hp : p ∉ a.primeFactors) :
    v p a * log p = 0 := by
  have h : a.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
  simp [v, h]

lemma paid_le_log (M a : ℕ) : paid M a ≤ log a := by
  have he : (∑ p ∈ a.primeFactors, v p a * log p) = log a :=
    (Real.log_nat_eq_sum_factorization a).symm
  rw [← he]
  calc
    paid M a = ∑ p ∈ smallPrimes M ∩ a.primeFactors, v p a * log p := by
      symm
      exact sum_subset inter_subset_left fun p hp hnot =>
        unpaid_zero (fun h => hnot (mem_inter.mpr ⟨hp, h⟩))
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg inter_subset_right ?_
      intro p hp _
      exact mul_nonneg (Nat.cast_nonneg _) (prime_log_pos (Nat.mem_primeFactors.mp hp).1).le

lemma paid_factorial {u : ℕ} (hu : u < M) : paid M u.factorial = log u.factorial := by
  have he : (∑ p ∈ u.factorial.primeFactors, v p u.factorial * log p) = log u.factorial :=
    (Real.log_nat_eq_sum_factorization u.factorial).symm
  rw [← he]
  symm
  refine sum_subset ?_ fun p _ hp => unpaid_zero hp
  intro p hp
  obtain ⟨hpr, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
  exact small_mem.mpr ⟨lt_of_le_of_lt (hpr.dvd_factorial.mp hdvd) hu, hpr⟩

lemma rate_nonneg (M : ℕ) : 0 ≤ rate M := by
  refine sum_nonneg fun p hp => ?_
  have hpr := (small_mem.mp hp).2
  exact div_nonneg (prime_log_pos hpr).le
    (sub_nonneg.mpr (by exact_mod_cast hpr.one_lt.le))

private lemma log_step {p : ℕ} (hp : p.Prime) :
    1 / ((p : ℝ) - 1) ≤ 3 * (log ((p + 1 : ℕ) : ℝ) - log p) := by
  have h₂ : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hpos : 0 < (p : ℝ) := by linarith
  have h := Real.one_sub_inv_le_log_of_pos (show 0 < ((p : ℝ) + 1) / p by positivity)
  rw [Real.log_div (by positivity) hpos.ne', inv_div] at h
  rw [Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ 3 / ((p : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by linarith : 0 < (p : ℝ) - 1) (by positivity)]
      linarith
    _ = 3 * (1 - (p : ℝ) / (p + 1)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)

lemma rate_le (M : ℕ) (hM : 1 ≤ M) : rate M ≤ 3 * (log M)^2 := by
  have hlogM : 0 ≤ log M := Real.log_nonneg (by exact_mod_cast hM)
  calc
    rate M ≤ ∑ p ∈ smallPrimes M,
        (3 * log M) * (log ((p + 1 : ℕ) : ℝ) - log p) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hlt,hpr⟩ := small_mem.mp hp
      have h1 : 1 < (p : ℝ) := by exact_mod_cast hpr.one_lt
      have h2 := Real.log_le_log (by linarith : 0 < (p : ℝ)) (by exact_mod_cast hlt.le : (p : ℝ) ≤ M)
      calc
        _ ≤ log M / ((p : ℝ) - 1) := div_le_div_of_nonneg_right h2 (by linarith)
        _ = log M * (1 / ((p : ℝ) - 1)) := by ring
        _ ≤ log M * (3 * (log ((p + 1 : ℕ) : ℝ) - log p)) :=
          mul_le_mul_of_nonneg_left (log_step hpr) hlogM
        _ = _ := by ring
    _ ≤ ∑ p ∈ range M, (3 * log M) * (log ((p + 1 : ℕ) : ℝ) - log p) := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
      intro p _ _
      apply mul_nonneg (by positivity)
      by_cases h : p = 0
      · simp [h]
      exact sub_nonneg.mpr (Real.log_le_log (by positivity)
        (by exact_mod_cast Nat.le_succ p : (p : ℝ) ≤ ((p + 1 : ℕ) : ℝ)))
    _ = _ := by
      rw [← Finset.mul_sum, sum_range_sub (fun j : ℕ => log j)]
      simp only [Nat.cast_zero, Real.log_zero, sub_zero]
      ring

/- A single scale works for the two product estimates below. -/
private lemma factorial_step {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * log y ≤ x * (log x - log 2) + 2 * y - x := by
  have h := Real.log_le_sub_one_of_pos (show 0 < 2 * y / x by positivity)
  rw [Real.log_div (by positivity) hx.ne', Real.log_mul (by norm_num) hy.ne'] at h
  have h' := (le_div_iff₀ hx).mp (show log 2 + log y - log x + 1 ≤ 2 * y / x by
    linarith only [h])
  linarith only [h']

private lemma factorial_aux (hn : 0 < (n : ℝ)) (u : ℕ) :
    (n : ℝ) * log u.factorial ≤
      u * (n : ℝ) * (log n - log 2) + (u : ℝ) * (u + 1) - u * (n : ℝ) := by
  induction u with
  | zero => simp
  | succ u ih =>
    have h := factorial_step hn (show 0 < (u : ℝ) + 1 by positivity)
    have hf : 0 < (u.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos u
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Real.log_mul (by positivity) hf.ne']
    linarith only [ih,h]

lemma log_factorial_upper {u : ℕ} (hu : u + 2 ≤ n) :
    log u.factorial ≤ (u : ℝ) * (log n - log 2) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h : (u : ℝ) + 1 ≤ n := by exact_mod_cast (show u + 1 ≤ n by omega)
  apply le_of_mul_le_mul_left _ hn
  linarith only [factorial_aux hn u, mul_le_mul_of_nonneg_left h (Nat.cast_nonneg u : (0 : ℝ) ≤ u)]

private lemma block_step {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hxy : 2 * y ≤ x) :
    x * log x - 2 * y ≤ x * log (x - y) := by
  have hx' : 0 < x - y := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hx hx')
  rw [Real.log_div hx.ne' hx'.ne'] at h
  have h' := (le_div_iff₀ hx').mp (show log x - log (x-y) + 1 ≤ x / (x-y) by
    linarith only [h])
  have hg := mul_nonneg (sub_nonneg.mpr hxy)
    (sub_nonneg.mpr (Real.log_le_log hx' (sub_le_self _ hy)))
  linarith only [h',hg]

private lemma block_aux (hn : 0 < (n : ℝ)) {d : ℕ} (hd : 2 * d ≤ n) :
    (d : ℝ) * n * log n - (d : ℝ) * (d - 1) ≤ (n : ℝ) * log (block n d) := by
  induction d with
  | zero => simp [block]
  | succ d ih =>
    have hd' : 2 * d ≤ n := by omega
    specialize ih hd'
    have hb : block n d ≠ 0 := Transfer.block_ne (by omega)
    have hstep := block_step hn (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (by exact_mod_cast hd')
    have he : block n (d + 1) = block n d * (n-d) := by rw [block, prod_range_succ, block]
    rw [he, Nat.cast_succ, Nat.cast_mul, Nat.cast_sub (by omega : d ≤ n),
      Real.log_mul (by exact_mod_cast hb) (by
        have : (d : ℝ) < n := by exact_mod_cast (show d < n by omega)
        linarith)]
    linarith only [ih,hstep]

lemma log_block_lower {d : ℕ} (hd : 2 ≤ d) (hn : 2 * d ≤ n) :
    (d : ℝ) * (log n - 1/2) ≤ log (block n d) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hd' : (d : ℝ) - 1 ≤ n / (2 : ℝ) := by
    have : 2 * (d : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  apply le_of_mul_le_mul_left _ hn'
  linarith only [block_aux hn' hn, mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg d)]

end Power373.TailLog
