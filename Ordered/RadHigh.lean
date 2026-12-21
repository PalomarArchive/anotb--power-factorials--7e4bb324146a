module

public import Ordered.Base

@[expose] public section

/-! # An upper bound for the sum of logarithmic radicals

A prime above P contributes at most its full multiplicity to the
logarithmic radical. A smaller prime contributes only once at each
multiple in the interval. -/

noncomputable section
open Real Finset Power373 Power373.TailLog
namespace Ordered

private def radSmall (P x : ℕ) : ℝ :=
  ∑ p ∈ smallPrimes (P+1), if p ∈ x.primeFactors then log p else 0

/-- Pay the full small-prime valuation and charge the radical only for
the distinct small primes present in the entry. -/
private theorem entry_upper (P x : ℕ) :
    paid (P+1) x + primeLog x ≤ log x + radSmall P x := by
  have hpaid : paid (P+1) x = ∑ p ∈ x.primeFactors,
      if p ∈ smallPrimes (P+1) then v p x * log p else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_comm]
    symm
    apply sum_subset inter_subset_left
    intro p hp hnot
    have hmiss : p ∉ x.primeFactors := fun h => hnot (mem_inter.mpr ⟨hp, h⟩)
    have hz : x.factorization p = 0 := Finsupp.notMem_support_iff.mp hmiss
    simp [v, hz]
  have hrad : radSmall P x = ∑ p ∈ x.primeFactors,
      if p ∈ smallPrimes (P+1) then log p else 0 := by
    unfold radSmall
    rw [← sum_filter, ← sum_filter, filter_mem_eq_inter, filter_mem_eq_inter, inter_comm]
  have hlog : log x = ∑ p ∈ x.primeFactors, v p x * log p :=
    Real.log_nat_eq_sum_factorization x
  rw [hpaid, hrad, hlog, primeLog, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  by_cases h : p ∈ smallPrimes (P+1)
  · simp [h]
  · obtain ⟨hpr, hdvd, hx⟩ := Nat.mem_primeFactors.mp hp
    have ho : 1 ≤ v p x := by
      unfold v
      exact_mod_cast (show 1 ≤ x.factorization p from hpr.factorization_pos_of_dvd hx hdvd)
    simp only [ite_eq_right h, zero_add, add_zero]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ho (prime_log_pos hpr).le

private theorem multiples_bound (a k : ℕ) {p : ℕ} (hp : p.Prime) :
    #{x ∈ Ioc a (a+k) | p ∣ x} ≤ 1 + k / p := by
  by_cases hk : k = 0
  · simp [hk]
  have split : (Ioc 0 (a+k)).filter (fun x => p ∣ x) =
      (Ioc 0 a).filter (fun x => p ∣ x) ∪ (Ioc a (a+k)).filter (fun x => p ∣ x) := by
    ext x
    simp only [mem_union, mem_filter, mem_Ioc]
    omega
  have hd : Disjoint ((Ioc 0 a).filter (fun x => p ∣ x))
      ((Ioc a (a+k)).filter (fun x => p ∣ x)) := by
    refine Finset.disjoint_left.mpr fun x h₁ h₂ => ?_
    exact (mem_Ioc.mp (mem_filter.mp h₂).1).1.not_ge (mem_Ioc.mp (mem_filter.mp h₁).1).2
  have hcount := congrArg Finset.card split
  rw [card_union_of_disjoint hd, Nat.Ioc_filter_dvd_card_eq_div,
    Nat.Ioc_filter_dvd_card_eq_div] at hcount
  have hh := Hickerson.Transfer.hits_le (n := a+k) (d := k) (by omega) hp.pos
  rw [Hickerson.Transfer.hits, Nat.add_sub_cancel] at hh
  have hdiv := Nat.div_le_div_right (Nat.sub_le k 1) (c := p)
  omega

private theorem prime_contribution (a k : ℕ) {p : ℕ} (hp : p.Prime) :
    (∑ x ∈ Ioc a (a+k), if p ∈ x.primeFactors then log p else 0) ≤
      log p + (k : ℝ) * (log p / ((p : ℝ) - 1)) := by
  have hsub : (Ioc a (a+k)).filter (fun x => p ∈ x.primeFactors) ⊆
      (Ioc a (a+k)).filter (fun x => p ∣ x) := by
    intro x hx
    obtain ⟨hi, hpx⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hi, (Nat.mem_primeFactors.mp hpx).2.1⟩
  have hc := (card_le_card hsub).trans (multiples_bound a k hp)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hdiv : ((k / p : ℕ) : ℝ) ≤ k / ((p : ℝ)-1) := by
    rw [le_div_iff₀' (sub_pos.mpr hp1)]
    calc
      _ ≤ (p : ℝ) * ((k / p : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (Nat.cast_nonneg _)
      _ ≤ _ := by exact_mod_cast Nat.mul_div_le k p
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  calc
    _ ≤ ((1 + k/p : ℕ) : ℝ) * log p :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (prime_log_pos hp).le
    _ ≤ (1 + (k : ℝ) / ((p : ℝ) - 1)) * log p := by
      rw [Nat.cast_add, Nat.cast_one]
      exact mul_le_mul_of_nonneg_right (add_le_add le_rfl hdiv) (prime_log_pos hp).le
    _ = _ := by ring

private theorem small_sum (P a k : ℕ) :
    (∑ x ∈ Ioc a (a+k), radSmall P x) ≤ theta P + (k : ℝ) * rate (P+1) := by
  unfold radSmall theta rate
  rw [sum_comm, Finset.mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun p hp => prime_contribution a k (small_mem.mp hp).2

private theorem paid_interval (P a k : ℕ) :
    paid (P+1) (block a k) = ∑ x ∈ Ioc a (a+k), paid (P+1) x := by
  have hn : ∀ x ∈ Ioc a (a+k), x ≠ 0 := fun x hx =>
    (lt_of_le_of_lt (Nat.zero_le a) (mem_Ioc.mp hx).1).ne'
  unfold paid v block
  simp only [Nat.factorization_prod_apply (g := fun x => x) hn, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_comm

/-- The weighted radical bound holds for every cutoff and every interval,
including the empty interval. -/
theorem rad_upper (P a k : ℕ) :
    paid (P+1) (block a k) + radMass a k ≤
      log (block a k) + theta P + (k : ℝ) * rate (P+1) := by
  have hlog : log (block a k) = ∑ x ∈ Ioc a (a+k), log x := by
    have hp (x : ℕ) (hx : x ∈ Ioc a (a+k)) : (x : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le a) (mem_Ioc.mp hx).1)).ne'
    rw [block, Nat.cast_prod, Real.log_prod hp]
  rw [paid_interval, radMass, ← sum_add_distrib]
  calc
    _ ≤ ∑ x ∈ Ioc a (a+k), (log x + radSmall P x) :=
      sum_le_sum fun x _ => entry_upper P x
    _ = log (block a k) + ∑ x ∈ Ioc a (a+k), radSmall P x := by
      rw [sum_add_distrib, hlog]
    _ ≤ _ := by rw [add_assoc]; exact add_le_add le_rfl (small_sum P a k)

end Ordered
