module

public import Power373.SpreadInterval
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section

/-! # Two separated primes of the same order

In the spectral estimate on the initial pair, a prime with positive
weight has order strictly below 40. One order class therefore has large
logarithmic mass. Removing its small primes leaves enough mass to apply
the binomial bound.
-/

noncomputable section
open Real Finset Hickerson
namespace Power373

variable {n : ℕ} {H : ℝ}

namespace Spread

private theorem heavy_class (pair : PairBound) (h : Big n H) :
    ∃ S : Finset ℕ, ∃ j : ℕ, (∀ p ∈ S, p.Prime ∧ p ∣ block n 2 ∧
      (block n 2).factorization p = j) ∧ H / 1000 < ∑ p ∈ S, log p := by
  have hn : 2 ≤ n := (by decide : 2 ≤ 4).trans h.hn
  have hn' : 0 < n - 1 := by omega
  have hH : 10^12 ≤ H := (by norm_num : (10 : ℝ)^12 ≤ 10^200).trans h.high
  have hthreshold : 27 ≤ log ((n-1 : ℕ) : ℝ) := by
    have hle : (n : ℝ) ≤ 2 * ((n-1 : ℕ) : ℝ) := by
      exact_mod_cast (show n ≤ 2 * (n-1) by omega)
    have hl := log_le_log (by positivity) hle
    rw [log_mul (by norm_num) (by positivity)] at hl
    linarith only [h.eq, hH, hl, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hpair := pair n hn hthreshold
  rw [← Transfer.block_two] at hpair
  let E := fun p => padicValNat p (block n 2)
  let f := fun p => (loss (E p) : ℝ) / 1000 * log p
  let D := (Transfer.primes n).filter fun p => loss (E p) ≠ 0
  have hlog : H ≤ log (block n 2 : ℝ) := by
    rw [h.eq, Transfer.block_two]
    exact log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ hn'))
  have hmass : (41 / 300 : ℝ) * H ≤ 10 + 2 * ∑ p ∈ D, log p := by
    have hkeep : ∀ p ∈ Transfer.primes n, f p ≠ 0 → loss (E p) ≠ 0 := by
      intro p _ hf he
      exact hf (by simp [f, he])
    change _ ≤ 10 + ∑ p ∈ Transfer.primes n, f p at hpair
    rw [← sum_filter_of_ne hkeep] at hpair
    refine ((mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 41 / 300)).trans
      hpair).trans (add_le_add_right ?_ _)
    rw [mul_sum]
    refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_right ?_ (log_natCast_nonneg p)
    have hcap : (loss (E p) : ℝ) ≤ 1304 := by exact_mod_cast Transfer.le_loss_cap (E p)
    linarith only [hcap]
  have hmap : ∀ p ∈ D, E p ∈ range 40 := by
    intro p hp
    rw [mem_range]
    by_contra! he
    have hl := Transfer.loss_antitone (by decide : (40 : ℕ) ≠ 0) he
    rw [show loss 40 = 0 by decide] at hl
    exact (mem_filter.mp hp).2 (Nat.eq_zero_of_le_zero hl)
  have hclass : ∃ j ∈ range 40, H / 1000 < ∑ p ∈ D with E p = j, log p := by
    by_contra! hbad
    have hs := sum_le_sum hbad
    rw [sum_fiberwise_of_maps_to hmap, sum_const, card_range, nsmul_eq_mul] at hs
    norm_num only [Nat.cast_ofNat] at hs
    linarith only [hH, hs, hmass]
  obtain ⟨j, _, hj⟩ := hclass
  refine ⟨D.filter (fun p => E p = j), j, ?_, hj⟩
  intro p hp
  obtain ⟨hd, he⟩ := mem_filter.mp hp
  obtain ⟨hp, hpos⟩ := mem_filter.mp hd
  have hprime := (Transfer.mem_primes.mp hp).2.2
  refine ⟨hprime, ?_, (Nat.factorization_def _ hprime).trans he⟩
  by_contra hdvd
  apply hpos
  rw [show E p = 0 from padicValNat.eq_zero_of_not_dvd hdvd, Transfer.loss_zero]

private theorem remove_small {S : Finset ℕ} (h : 10^12 ≤ H) (hp : ∀ p ∈ S, p.Prime)
    (hS : H / 1000 < ∑ p ∈ S, log p) :
    H / 2000 < ∑ p ∈ S.filter (fun p : ℕ => H / 10000 ≤ (p : ℝ)), log p := by
  have hx : 0 ≤ H / 10000 := by linarith only [h]
  have hlow : (∑ p ∈ S.filter (fun p : ℕ => ¬ H / 10000 ≤ (p : ℝ)), log p) ≤
      3 * (H / 10000) := by
    have h4 : log 4 ≤ 3 := by
      linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    refine le_trans ?_ ((Chebyshev.theta_le_log4_mul_x hx).trans
      (mul_le_mul_of_nonneg_right h4 hx))
    rw [Chebyshev.theta_eq_sum_primesLE]
    apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => log_natCast_nonneg p)
    intro p hmem
    obtain ⟨hm, hlt⟩ := mem_filter.mp hmem
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (lt_of_not_ge hlt).le, hp p hm⟩
  rw [← sum_filter_add_sum_filter_not S (fun p => H / 10000 ≤ (p : ℝ))] at hS
  linarith only [hS, hlow, h]

end Spread

theorem spread (pair : PairBound) (h : Big n H)
    (hub : ∀ r : ℕ, r.Prime → r ∣ block n 2 → (r : ℝ) ≤ 10^10 * H) : TwoPrimes n H := by
  have hH : 10^12 ≤ H := (by norm_num : (10 : ℝ)^12 ≤ 10^200).trans h.high
  obtain ⟨S, j, hP, hweight⟩ := Spread.heavy_class pair h
  have hbig := Spread.remove_small hH (fun p hp => (hP p hp).1) hweight
  obtain ⟨p, hp, q, hq, hpq, hgap⟩ := Spread.separated hH
    (S := S.filter (fun p : ℕ => H / 10000 ≤ (p : ℝ)))
    (fun p hm => (hP p (mem_filter.mp hm).1).1)
    (fun _ hm => (mem_filter.mp hm).2)
    (fun p hm => hub p (hP p (mem_filter.mp hm).1).1 (hP p (mem_filter.mp hm).1).2.1)
    hbig
  obtain ⟨hp', hpd, hpe⟩ := hP p (mem_filter.mp hp).1
  obtain ⟨hq', hqd, hqe⟩ := hP q (mem_filter.mp hq).1
  exact ⟨p, q, hp', hq', hpq, (mem_filter.mp hp).2, hub q hq' hqd, hgap, hpd, hqd,
    by rw [v, v, hpe, hqe]⟩

end Power373
