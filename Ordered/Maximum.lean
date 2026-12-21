module

public import Ordered.Base
public import Ordered.Factors
public import Mathlib.Algebra.Order.BigOperators.Group.List

@[expose] public section

/-! # Bounding each left endpoint from the residual factorials

The final two entries of a block have all their prime factors in the
residual product. Each such prime is at most the sum of its indices.
-/

noncomputable section
open Real Finset Power373 Power373.TailLog
namespace Ordered

theorem log_upper {b K : ℝ} (hb : 1 ≤ b) (hb' : b ≤ 2) (inp : PairInput b K)
    (xs : List (ℕ × ℕ)) (us : List ℕ) (hgap : ∀ x ∈ xs, x.2 + 2 ≤ x.1)
    (heq : (xs.map fun x => block x.2 (x.1-x.2)).prod = (us.map Nat.factorial).prod)
    (x : ℕ × ℕ) (hx : x ∈ xs) : log x.1 ≤ K + 8 * (us.sum : ℝ) := by
  have hg := hgap x hx
  have hblock : block x.2 (x.1-x.2) ∣ (us.map Nat.factorial).prod := by
    rw [← heq]
    exact List.dvd_prod (List.mem_map_of_mem hx)
  have entry (t : ℕ) (hl : x.2 < t) (hr : t ≤ x.1) : t ∣ block x.2 (x.1-x.2) := by
    unfold block
    exact Finset.dvd_prod_of_mem (fun i : ℕ => i) (mem_Ioc.mpr ⟨hl, by omega⟩)
  have hs : ((x.1-1) * x.1).primeFactors ⊆ smallPrimes (us.sum+1) := by
    intro p hm
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hm
    have hdiv : p ∣ block x.2 (x.1-x.2) := by
      rcases hp.dvd_mul.mp hd with h | h
      · exact h.trans (entry (x.1-1) (by omega) (Nat.sub_le _ _))
      · exact h.trans (entry x.1 (by omega) le_rfl)
    obtain ⟨u, hu, hpu⟩ := hp.prime.exists_mem_multiset_map_dvd
      (s := (us : Multiset ℕ)) (f := Nat.factorial) (hdiv.trans hblock)
    have hle := (hp.dvd_factorial.mp hpu).trans (List.le_sum_of_mem (show u ∈ us from hu))
    exact small_mem.mpr ⟨Nat.lt_succ_of_le hle, hp⟩
  have hrad : primeLog ((x.1-1) * x.1) ≤ theta us.sum :=
    sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => Real.log_natCast_nonneg p)
  have h := inp (x.1-1) (by omega)
  rw [Nat.sub_add_cancel (show 1 ≤ x.1 by omega)] at h
  have hu := mul_le_mul_of_nonneg_left (hrad.trans (theta_le us.sum)) (zero_le_one.trans hb)
  linarith only [h, hu, mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg (α := ℝ) us.sum)]

end Ordered
