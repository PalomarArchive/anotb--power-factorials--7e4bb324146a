module

public import Ordered.Base

@[expose] public section

/-!
# Charges on the two sides of the ordered factorial identity

Small residual factorials are paid in full. For larger ones, the saving
in the logarithm of a factorial absorbs the error in the small-prime sum.
On a block starting beyond R, the main terms of the two sums cancel.
-/

noncomputable section
open Real Finset Power373 Power373.TailLog
namespace Ordered

variable {R P : ℕ}

private theorem block_log_lower {a k : ℕ} (hR : 0 < R) (ha : R ≤ a+1) :
    (k : ℝ) * log R ≤ log (block a k) := by
  have hpos (x : ℕ) (hx : x ∈ Ioc a (a+k)) : (x : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le a) (mem_Ioc.mp hx).1)).ne'
  rw [block, Nat.cast_prod, Real.log_prod hpos]
  calc
    _ = ∑ _x ∈ Ioc a (a+k), log R := by simp
    _ ≤ _ := by
      refine sum_le_sum fun x hx => Real.log_le_log (Nat.cast_pos.mpr hR) ?_
      exact Nat.cast_le.mpr (ha.trans (mem_Ioc.mp hx).1)

private theorem residual_small {u : ℕ} (hu : 2 ≤ u) (hp : u ≤ P)
    (hlim : lam R P ≤ 7/8) : (u : ℝ)/40 ≤ charge R P u.factorial := by
  have hpos : 1 ≤ u := by omega
  have he : block 1 (u-1) = u.factorial := by
    simpa [show 1 + (u-1) = u by omega] using block_fact 1 (u-1)
  have hl := block_log_lower (R := 2) (a := 1) (k := u-1) (by decide) (by decide)
  rw [he, Nat.cast_sub hpos, Nat.cast_one, Nat.cast_ofNat] at hl
  have hu' : 2 ≤ (u : ℝ) := by exact_mod_cast hu
  have hhalf : (1 : ℝ)/2 ≤ log 2 := by
    linarith only [Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hlo : (u : ℝ)/4 ≤ log u.factorial := by
    linarith only [hu', hl, mul_le_mul_of_nonneg_left hhalf
      (show 0 ≤ (u : ℝ)-1 by linarith only [hu'])]
  rw [charge, paid_factorial (Nat.lt_succ_of_le hp)]
  have hnonneg : 0 ≤ log u.factorial := (by positivity : 0 ≤ (u : ℝ)/4).trans hlo
  linarith only [hlo, hu', mul_le_mul_of_nonneg_right hlim hnonneg]

/-- Sum the tangent inequality for log at u over 1 through u. -/
private theorem log_fac_saving {u : ℕ} (hu : 2 ≤ u) :
    log u.factorial ≤ (u : ℝ) * (log u - 1/10) := by
  have hu' : 2 ≤ (u : ℝ) := by exact_mod_cast hu
  have h0 : 0 < (u : ℝ) := by linarith
  have aux (k : ℕ) :
      2 * (u : ℝ) * log k.factorial ≤ 2 * u * k * (log u - 1) + (k : ℝ) * (k+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hp : 0 < (k : ℝ) + 1 := by positivity
      have h := Real.log_le_sub_one_of_pos (div_pos hp h0)
      rw [Real.log_div hp.ne' h0.ne'] at h
      have ht := (le_div_iff₀ h0).mp (show log ((k : ℝ)+1) - log u + 1 ≤
        ((k : ℝ)+1)/u by linarith only [h])
      have hf : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr k.factorial_pos
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Real.log_mul hp.ne' hf.ne']
      linarith only [ht, ih]
  apply le_of_mul_le_mul_left _ (show 0 < 2 * (u : ℝ) by positivity)
  linarith only [aux u, hu', mul_le_mul_of_nonneg_right hu' h0.le]

private theorem rate_eq (hr : 1024 ≤ log R) :
    rate (P+1) = lam R P * log R := by
  rw [lam, div_mul_cancel₀ _ (show log R ≠ 0 by linarith)]

/-- If the residual is at most 1600P then its logarithm is well below log R.
Otherwise u/20 absorbs 40P with room for the required u/40. -/
private theorem absorb_error {u : ℕ} (hr : 1024 ≤ log R) (hp : 2 ≤ P)
    (hgap : log P ≤ 3/4*log R + 3) (hlam : 1/2 ≤ lam R P)
    (hpu : P ≤ u) (huR : u ≤ R) :
    (u : ℝ)/40 ≤ lam R P * u * (log R - log u + 1/10) - 40*P := by
  have hp0 : 0 < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hpu' : (P : ℝ) ≤ u := by exact_mod_cast hpu
  have hu0 := hp0.trans_le hpu'
  have hprod := mul_le_mul_of_nonneg_right hlam hu0.le
  have hnonneg : 0 ≤ lam R P * u := (by positivity : (0 : ℝ) ≤ 1/2*u).trans hprod
  by_cases big : 1600 * (P : ℝ) ≤ u
  · have hlog := Real.log_le_log hu0 (Nat.cast_le.mpr huR)
    have hmul := mul_le_mul_of_nonneg_left
      (show 1/10 ≤ log R - log u + 1/10 by linarith only [hlog]) hnonneg
    linarith only [hprod, hmul, big]
  · have hratio : (u : ℝ) / (40 * P) ≤ 40 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [big]
    have h := Real.log_le_sub_one_of_pos (show 0 < (u : ℝ)/(40 * P) by positivity)
    rw [Real.log_div hu0.ne' (by positivity), Real.log_mul (by norm_num) hp0.ne'] at h
    have hlog : 100 ≤ log R - log u + 1/10 := by
      linarith only [hr, hgap, h, hratio,
        Real.log_le_sub_one_of_pos (show (0 : ℝ) < 40 by norm_num)]
    linarith only [hprod, mul_le_mul_of_nonneg_left hlog hnonneg, hpu', hu0]

theorem residual_lower (hr : 1024 ≤ log R) (hp : 2 ≤ P)
    (hlog : log R/2 ≤ log P) (hgap : log P ≤ 3/4*log R + 3)
    (hlam : 1/2 ≤ lam R P) (hlim : lam R P ≤ 7/8)
    (hcount : ((smallPrimes (P+1)).card : ℝ)*log P ≤ 10 * P)
    (hfac : ∀ u : ℕ, 2 ≤ u → P ≤ u →
      0 ≤ (u:ℝ)*rate (P+1) - paid (P+1) u.factorial ∧
      (u:ℝ)*rate (P+1) - paid (P+1) u.factorial ≤
        2*((smallPrimes (P+1)).card:ℝ)*log u)
    {u : ℕ} (hu : 2 ≤ u) (huR : u ≤ R) :
    (u:ℝ)/40 ≤ charge R P u.factorial := by
  rcases le_total u P with h | h
  · exact residual_small hu h hlim
  have hu0 : 0 < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  have hlu : log u ≤ 2 * log P := by
    linarith only [Real.log_le_log hu0 (Nat.cast_le.mpr huR), hlog]
  have hdef : (u : ℝ)*rate (P+1) - paid (P+1) u.factorial ≤ 40*P := by
    have hc := mul_le_mul_of_nonneg_left hlu (Nat.cast_nonneg (smallPrimes (P+1)).card)
    linarith only [hc, hcount, (hfac u hu h).2]
  rw [rate_eq hr] at hdef
  refine (absorb_error hr hp hgap hlam h huR).trans ?_
  have hmul := mul_le_mul_of_nonneg_left (log_fac_saving hu)
    (show 0 ≤ lam R P by linarith only [hlam])
  unfold charge
  linarith only [hdef, hmul]

private theorem block_paid (P a k : ℕ) :
    paid (P+1) a.factorial + paid (P+1) (block a k) = paid (P+1) (a+k).factorial := by
  rw [← block_fact, paid, paid, paid, ← sum_add_distrib]
  exact sum_congr rfl fun p _ => by
    rw [v_add p _ _ a.factorial_ne_zero (block_pos a k).ne', add_mul]

theorem block_upper (hr : 1024 ≤ log R) (hp : 2 ≤ P)
    (_hlog : log R/2 ≤ log P) (hgap : log P ≤ 3/4*log R + 3)
    (hlam : 1/2 ≤ lam R P) (_hlim : lam R P ≤ 7/8)
    (_hcount : ((smallPrimes (P+1)).card : ℝ)*log P ≤ 10 * P)
    (hfac : ∀ u : ℕ, 2 ≤ u → P ≤ u →
      0 ≤ (u:ℝ)*rate (P+1) - paid (P+1) u.factorial ∧
      (u:ℝ)*rate (P+1) - paid (P+1) u.factorial ≤
        2*((smallPrimes (P+1)).card:ℝ)*log u)
    {a k : ℕ} (ha : R ≤ a) (_hk : 2 ≤ k) :
    charge R P (block a k) ≤ 2*((smallPrimes (P+1)).card:ℝ)*log a := by
  have hr0 : 0 < R := Nat.pos_of_ne_zero fun h => by norm_num [h] at hr
  have hp0 : 0 < P := by omega
  have hpr : P ≤ R := Nat.cast_le.mp
    ((Real.log_le_log_iff (Nat.cast_pos.mpr hp0) (Nat.cast_pos.mpr hr0)).mp
      (by linarith only [hr, hgap]))
  have ha' := (hfac a (by omega) (by omega)).2
  have hb' := (hfac (a+k) (by omega) (by omega)).1
  rw [Nat.cast_add] at hb'
  have he : (k : ℝ)*rate (P+1) ≤ lam R P * log (block a k) := by
    rw [rate_eq hr, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (block_log_lower hr0 (by omega)) (by linarith only [hlam])
  unfold charge
  linarith only [block_paid P a k, ha', hb', he]

end Ordered
