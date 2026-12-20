module

public import Power373.Base
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-! # Logarithmic mass of primes in a narrow interval

Every prime of a sufficiently short interval divides a single binomial
coefficient. Evaluating the binomial expansion at a fixed small argument
bounds its logarithm uniformly over all the allowed interval lengths.
-/

noncomputable section
open Real Finset
namespace Power373.Spread

private theorem log_choose {q k : ℕ} (hk : k ≤ q) :
    log (q.choose k : ℝ) ≤ (q : ℝ) / 10^16 + 144 * k := by
  let x : ℝ := ((10 : ℝ)^16)⁻¹
  have hx : 0 < x := by unfold x; positivity
  have hbin : x^k * (q.choose k : ℝ) ≤ (x + 1)^q := by
    rw [add_pow]
    simp only [one_pow, mul_one]
    exact single_le_sum (f := fun i => x^i * (q.choose i : ℝ))
      (fun i _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hk))
  have hc : 0 < (q.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hl := log_le_log (by positivity) hbin
  rw [log_mul (by positivity) hc.ne', log_pow, log_pow] at hl
  have hu : log (x + 1) ≤ x := by
    linarith only [log_le_sub_one_of_pos (show 0 < x + 1 by positivity)]
  have hd : -144 ≤ log x := by
    rw [show x = ((10 : ℝ)^16)⁻¹ from rfl, log_inv, log_pow]
    norm_num
    linarith only [log_le_sub_one_of_pos (show (0 : ℝ) < 10 by norm_num)]
  have hu' := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) q)
  have hd' := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) k)
  change _ ≤ (q : ℝ) * ((10 : ℝ)^16)⁻¹ at hu'
  rw [← div_eq_mul_inv] at hu'
  calc
    _ = (k * log x + log (q.choose k : ℝ)) - k * log x := by ring
    _ ≤ (q : ℝ) / 10^16 - k * (-144) := sub_le_sub (hl.trans hu') hd'
    _ = _ := by ring

/-- A set carrying this much log mass has two widely separated primes.
Taking the interval length inclusive of both endpoints also handles a singleton. -/
theorem separated {H : ℝ} (h : 10^12 ≤ H) {S : Finset ℕ}
    (hP : ∀ p ∈ S, p.Prime)
    (hlo : ∀ p ∈ S, H / 10000 ≤ (p : ℝ))
    (hhi : ∀ p ∈ S, (p : ℝ) ≤ 10^10 * H)
    (hweight : H / 2000 < ∑ p ∈ S, log p) :
    ∃ p ∈ S, ∃ q ∈ S, p < q ∧ (p : ℝ) + H / 10^12 ≤ q := by
  have hne : S.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at hweight
    linarith only [h, hweight]
  let p := S.min' hne
  let q := S.max' hne
  have hp : p ∈ S := min'_mem _ _
  have hq : q ∈ S := max'_mem _ _
  have hpq : p ≤ q := min'_le _ _ hq
  have hsep : (p : ℝ) + H / 10^12 ≤ q := by
    by_contra! hn
    let k := q - p + 1
    have hp' := (hP p hp).two_le
    have hk : k ≤ q := by unfold k; omega
    have hk' : (k : ℝ) ≤ 2 * H / 10^12 := by
      rw [show k = q - p + 1 from rfl, Nat.cast_add, Nat.cast_sub hpq, Nat.cast_one]
      linarith only [h, hn]
    have hkp : k < p := by
      have : (k : ℝ) < p := by linarith only [h, hk', hlo p hp]
      exact_mod_cast this
    have hdvd : (∏ r ∈ S, r) ∣ q.choose k := by
      refine prod_primes_dvd _ (fun r hr => (hP r hr).prime) ?_
      intro r hr
      have hpr : p ≤ r := min'_le _ _ hr
      exact (hP r hr).dvd_choose (hkp.trans_le hpr) (by unfold k; omega) (le_max' _ _ hr)
    have hint : (∏ r ∈ S, r : ℕ) ≤ q.choose k :=
      Nat.le_of_dvd (Nat.choose_pos hk) hdvd
    have hprod : 0 < ∏ r ∈ S, r := prod_pos fun r hr => (hP r hr).pos
    have hlog := log_le_log (Nat.cast_pos.mpr hprod) (Nat.cast_le.mpr hint)
    rw [Nat.cast_prod, log_prod (fun r hr => (Nat.cast_pos.mpr (hP r hr).pos).ne')] at hlog
    linarith only [h, hweight, hlog, log_choose hk, hhi q hq, hk']
  have hlt : (p : ℝ) < q := by linarith only [h, hsep]
  exact ⟨p, hp, q, hq, by exact_mod_cast hlt, hsep⟩

end Power373.Spread
