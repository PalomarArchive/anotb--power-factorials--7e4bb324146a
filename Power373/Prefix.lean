module

public import Power373.Base
public import Hickerson.ThetaBound
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section

/-! # A large prime factor in every short prefix

The spectral envelope for consecutive pairs bounds the mass of a prefix
by one allowance per prime and a surcharge for repeats. The latter is
bounded by the logarithm of the factorial of the prefix length.
-/

noncomputable section
open Real Finset Hickerson Hickerson.Transfer
namespace Power373

variable {n : ℕ} {H : ℝ}

private theorem wt_le_log {p : ℕ} (hp : p.Prime) :
    (wt p : ℝ) ≤ 514 * log p := by
  have hpow : (2 : ℝ) ^ (p ^ 256).log2 ≤ (p : ℝ) ^ 256 := by
    exact_mod_cast Nat.log2_self_le (pow_ne_zero 256 hp.ne_zero)
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at hlog
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hhalf : (1 : ℝ) / 2 ≤ log 2 := by linarith only [Real.log_two_gt_d9]
  have hlo := mul_le_mul_of_nonneg_left hhalf
    (Nat.cast_nonneg (α := ℝ) (p ^ 256).log2)
  rw [wt, Nat.cast_add, Nat.cast_one]
  linarith only [hlog, hlo, hhalf, Real.log_le_log (by norm_num) hp2]

private theorem repeated_weight (d b : ℕ) :
    ((∑ p ∈ primes b, d / p * wt p : ℕ) : ℝ) ≤ 514 * (d * log d) := by
  have hb (p : ℕ) (hp : p ∈ primes b) : p.Prime := (mem_primes.mp hp).2.2
  have hdvd : (∏ p ∈ primes b, p ^ (d / p)) ∣ d.factorial := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro p hp q hq hne
      exact Nat.coprime_iff_isRelPrime.mp
        (Nat.coprime_pow_primes _ _ (hb p hp) (hb q hq) hne)
    · exact fun p hp => Hickerson.pow_div_dvd_factorial d p (hb p hp)
  have hprod : (∏ p ∈ primes b, (p : ℝ) ^ (d / p)) ≤ (d : ℝ) ^ d := by
    exact_mod_cast (Nat.le_of_dvd d.factorial_pos hdvd).trans d.factorial_le_pow
  have hpos (p : ℕ) (hp : p ∈ primes b) : 0 < (p : ℝ) ^ (d / p) :=
    pow_pos (Nat.cast_pos.mpr (hb p hp).pos) _
  have hsum := Real.log_le_log (Finset.prod_pos hpos) hprod
  rw [Real.log_prod (fun p hp => (hpos p hp).ne'), Real.log_pow] at hsum
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 514))
  rw [Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [Nat.cast_mul, Real.log_pow, mul_left_comm (514 : ℝ)]
  exact mul_le_mul_of_nonneg_left (wt_le_log (hb p hp)) (Nat.cast_nonneg _)

private theorem total_bound {d : ℕ} (b : ℕ) (hd : 2 ≤ d) (hdn : d ≤ n) :
    (total n d b : ℝ) ≤
      3840000 * d + 1304 * (514 * b + 514 * (d * log d)) := by
  have hf : 15 * (s d / 2) * 1000 * 256 ≤ 3840000 * d := by
    unfold s
    omega
  have hc : price n d b ≤
      1304 * (T b + ∑ p ∈ primes b, d / p * wt p) := by
    change (∑ p ∈ primes b, charge n d p * wt p) ≤
      1304 * ((∑ p ∈ primes b, wt p) + ∑ p ∈ primes b, d / p * wt p)
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpr := (mem_primes.mp hp).2.2
    have hu : hits n d p ≤ 1 + d / p :=
      (hits_le (by omega) hpr.pos).trans
        (Nat.add_le_add_left (Nat.div_le_div_right (Nat.sub_le d 1)) 1)
    have hcharge := (charge_hits hdn hpr).trans (Nat.mul_le_mul_left 1304 hu)
    simpa only [mul_assoc, add_mul, one_mul] using Nat.mul_le_mul_right (wt p) hcharge
  have hm := Nat.add_le_add hf <| hc.trans <| Nat.mul_le_mul_left 1304 <|
    Nat.add_le_add_right (Hickerson.Theta.T_linear b) _
  have hm' : (total n d b : ℝ) ≤
      3840000 * d + 1304 * (514 * b + ((∑ p ∈ primes b, d / p * wt p : ℕ) : ℝ)) := by
    unfold total
    exact_mod_cast hm
  linarith only [hm', repeated_weight d b]

private theorem short_prefix_size (h : Big n H) {d : ℕ} (hd : 2 ≤ d)
    (hdH : (d : ℝ) ≤ H^4) :
    2^40 ≤ n - d ∧ 2*d ≤ n ∧ log d ≤ H / 1000 := by
  have h1 : 1 ≤ H := by linarith only [h.high]
  have hpow : H ≤ H ^ 6 := by
    simpa only [pow_one] using pow_le_pow_right₀ h1 (by decide : 1 ≤ 6)
  have hd6 := hdH.trans (pow_le_pow_right₀ h1 (by decide : 4 ≤ 6))
  have hdn : (2 : ℝ)^40 + d ≤ n := by linarith only [h.high, hpow, hd6, h.room]
  have hdn' : 2^40 + d ≤ n := by exact_mod_cast hdn
  have htwice : (2 : ℝ) * d ≤ n := by linarith only [hd6, h.room]
  refine ⟨by omega, by exact_mod_cast htwice, ?_⟩
  have hdpos : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl := Real.log_le_log hdpos hdH
  rw [Real.log_pow, Nat.cast_ofNat] at hl
  have hls : log H ≤ (log H)^2 := by
    have hlog : 1 ≤ log H := by linarith only [h.large]
    simpa only [pow_two, mul_one] using
      mul_le_mul_of_nonneg_left hlog (zero_le_one.trans hlog)
  linarith only [hl, hls, h.small, h.large]

private theorem envelope_lower (h : Big n H) {d W : ℕ}
    (hnd : 2^40 ≤ n - d) (htwice : 2*d ≤ n)
    (hw : (n - d) ^ (s d) ≤ W) :
    (d : ℝ) * H / 2 ≤ log W := by
  have hpos : 0 < ((n-d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnb : (n : ℝ) ≤ 2 * ((n-d : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ 2 * (n-d) by omega)
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by have := h.hn; omega)
  have hlog := Real.log_le_log hnpos hnb
  rw [Real.log_mul (by norm_num) hpos.ne', ← h.eq] at hlog
  have hhalf : H / 2 ≤ log ((n-d : ℕ) : ℝ) := by
    linarith only [hlog, h.high, Real.log_two_lt_d9]
  have hw' : ((n-d : ℕ) : ℝ) ^ (s d) ≤ W := by exact_mod_cast hw
  have hl := Real.log_le_log (pow_pos hpos _) hw'
  rw [Real.log_pow] at hl
  rw [mul_div_assoc]
  exact (mul_le_mul (Nat.cast_le.mpr (show d ≤ s d from Nat.le_add_right _ _))
    hhalf (by linarith only [h.high]) (Nat.cast_nonneg _)).trans hl

/-- A prime of size at least one hundredth of the prefix length times the
logarithmic height divides every prefix of length between two and H⁴. -/
theorem «prefix» (pair : PairBound) (h : Big n H) : Prefix n H := by
  intro j hj hjH
  obtain ⟨hnd, htwice, hlj⟩ := short_prefix_size h hj hjH
  have hH : (10000 : ℝ) ≤ H := by linarith only [h.high]
  have hjpos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
  let b := ⌊(j : ℝ) * H / 100⌋₊
  by_contra hex
  have hb (p : ℕ) (hp : p.Prime) (hd : p ∣ block n j) : p ≤ b :=
    Nat.le_floor (le_of_not_ge (fun hle => hex ⟨p, hp, hd, hle⟩))
  obtain ⟨W, _, hw, hs⟩ := envelope pair hnd hj hb
  have hlo := envelope_lower h hnd htwice hw
  have htotal := total_bound (n := n) b hj (by omega)
  have hb' : (b : ℝ) ≤ (j : ℝ) * H / 100 :=
    Nat.floor_le (div_nonneg (mul_nonneg hjpos.le (by linarith only [hH])) (by norm_num))
  have hcost := mul_le_mul_of_nonneg_left
    (show log 2 ≤ 1 by linarith only [Real.log_two_lt_d9])
    (show 0 ≤ 3 * (total n j b : ℝ) by positivity)
  have hmid := mul_le_mul_of_nonneg_left hlj hjpos.le
  have hheight := mul_le_mul_of_nonneg_left hH hjpos.le
  linarith only [hs, hlo, htotal, hb', hcost, hmid, hheight, hjpos]

end Power373
