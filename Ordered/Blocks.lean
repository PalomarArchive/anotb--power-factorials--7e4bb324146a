module

public import Ordered.Scale
public import Ordered.RadLow
public import Ordered.RadHigh
public import Ordered.Endpoints

@[expose] public section

/-! # A uniform upper bound for the charge of each interval -/

noncomputable section
open Real Finset Power373 Power373.TailLog
namespace Ordered

variable {R P a k : ℕ} {b K : ℝ}

private theorem block_charge_low (h : Scale R P b) (ha : R ≤ a) (hk : 2 ≤ k)
    (low : log a ≤ 24 * log R) : charge R P (block a k) ≤ 960 * P := by
  have hπ := prime_count h.hp
  have hb := block_upper h.hr h.hp h.hlog h.hgap h.hlam h.hlim hπ
    (fun _ hu hle => paid_fac hu h.hp hle) ha hk
  have hlog : log a ≤ 48 * log P := by linarith only [low, h.hlog]
  have hm := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (smallPrimes (P+1)).card)
  linarith only [hb, hm, hπ]

/-- The radical gain on the triples pays for all but four entries. -/
private theorem block_charge_high (h : Scale R P b) (hK : 0 ≤ K)
    (hmax : K ≤ log R) (inp : PairInput b K) (ha : R ≤ a) (hk : 2 ≤ k)
    (high : 24 * log R ≤ log a) : charge R P (block a k) ≤ 12 * P := by
  have hL := Real.log_natCast_nonneg R
  have hR : 1 ≤ R := Nat.pos_of_ne_zero fun he => by
    have hr := h.hr
    norm_num [he] at hr
  have hA : rate (P+1) ≤ log R := by
    linarith only [(rate_bounds h.hp).2, h.hgap, h.hr]
  have hK' : K / (2*b) ≤ log R := by
    rw [div_le_iff₀ (by linarith only [h.hb] : 0 < 2*b)]
    exact hmax.trans (le_mul_of_one_le_right hL (by linarith only [h.hb]))
  have budget := mul_le_mul_of_nonneg_left
    (show rate (P+1) + K / (2*b) ≤ 2 * log R by linarith only [hA, hK'])
    (Nat.cast_nonneg k)
  rw [mul_add, ← mul_div_assoc] at budget
  have gain : 2 * log R ≤ log a / (6*b) := by
    rw [le_div_iff₀ (by linarith only [h.hb] : 0 < 6*b)]
    linarith only [high, mul_le_mul_of_nonneg_right h.hb' hL]
  have triples : ((k : ℝ)-4) * (2 * log R) ≤
      max ((k : ℝ)-4) 0 / (6*b) * log a := calc
    _ ≤ max ((k : ℝ)-4) 0 * (2 * log R) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max ((k : ℝ)-4) 0 * (log a / (6*b)) :=
      mul_le_mul_of_nonneg_left gain (le_max_right _ _)
    _ = _ := by ring
  have main := mul_le_mul_of_nonneg_right h.alpha (Real.log_natCast_nonneg (block a k))
  unfold exponent at main
  unfold charge
  linarith only [rad_lower h.hb hK inp (hR.trans ha) hk, rad_upper P a k,
    theta_le P, main, budget, triples, h.large]

theorem block_charge (h : Scale R P b) (hK : 0 ≤ K) (hmax : K ≤ log R)
    (inp : PairInput b K) (ha : R ≤ a) (hk : 2 ≤ k) :
    charge R P (block a k) ≤ 1000 * P := by
  by_cases high : 24 * log R ≤ log a
  · exact (block_charge_high h hK hmax inp ha hk high).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
  · exact (block_charge_low h ha hk (le_of_not_ge high)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))

end Ordered
