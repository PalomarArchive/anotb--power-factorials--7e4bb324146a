module

public import Power373.TestsReal
public import Power373.Valuation

@[expose] public section

/-! # Two additive tests for factorial powers

The first test is the binary valuation. The second subtracts the
valuations at two primes with equal initial orders. On every block
shorter than the smaller prime, both valuations retain their initial
values. On longer blocks, the factorial lower bound at the larger
prime preserves the leading coefficient of one. -/

noncomputable section
open Real Hickerson
namespace Power373

variable {n : ℕ} {H : ℝ}

theorem binary_test (h : Big n H) : Test n H (v 2) 2 ⌈H⌉₊ (10^9 * H) := by
  obtain ⟨hm, hm', hmB, hjB, hB⟩ := TestBound.binary_size h
  have hlo (u : ℕ) (hu : 1 ≤ u) :
      (u : ℝ) - (1 + log u / log 2) ≤ v 2 u.factorial := by
    have hv := v_fac_lower Nat.prime_two hu
    norm_num at hv
    exact sub_le_iff_le_add.mpr hv
  refine ⟨v_add 2, hm, hm', hmB, le_rfl, by simpa using hjB, hB,
    fun u _ _ => v_nonneg 2 u.factorial, ?_, ?_, ?_, ?_⟩
  · intro u hu _ hu'
    have huH := hm.trans (Nat.cast_le.mpr hu)
    have hu0 : 0 < (u : ℝ) := (TestBound.pos h).trans_le huH
    exact (TestBound.binary_near h huH hu').trans (hlo u (Nat.cast_pos.mp hu0))
  · intro u hu hn
    have hh := TestBound.pos h
    have hu0 : 0 < (u : ℝ) := lt_of_lt_of_le (by positivity) hu
    have hc : (1 : ℝ) ≤ 10^32 * H := by linarith only [TestBound.high h]
    have hf := TestBound.far h TestBound.two zero_le_one hc hu
      (Nat.cast_le.mpr (by omega : u ≤ n))
    rw [one_mul] at hf
    exact hf.trans (hlo u (Nat.cast_pos.mp hu0))
  · intro d hd _ hd'
    exact False.elim (hd'.not_ge hd)
  · intro d hd hn
    have hv := v_block_upper Nat.prime_two hd hn
    norm_num at hv
    exact hv.trans (add_le_add le_rfl (TestBound.binary_error h))

private theorem gap_add (p q : ℕ) : IsAdd (gap p q) := by
  intro a b ha hb
  simp only [gap, v_add p a b ha hb, v_add q a b ha hb]
  ring

private theorem gap_lower {p q u : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : 0 ≤ A p q) (hs : ∀ x : ℝ, A p q * (x / ((p : ℝ)-1) - x / ((q : ℝ)-1)) = x)
    (hu : 1 ≤ u) :
    (u : ℝ) - A p q * (1 + log u / log p) ≤ gap p q u.factorial := by
  calc
    _ = A p q * ((u : ℝ) / ((p : ℝ)-1) - u / ((q : ℝ)-1)) -
        A p q * (1 + log u / log p) := by rw [hs]
    _ = A p q * (((u : ℝ) / ((p : ℝ)-1) - (1 + log u / log p)) -
        u / ((q : ℝ)-1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sub_le_sub (v_fac_lower hp hu) (v_fac_upper hq u)) ha

theorem diff_test (h : Big n H) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hp' : H / 10000 ≤ (p : ℝ)) (hq' : (q : ℝ) ≤ 10^10 * H)
    (hd : (p : ℝ) + H / 10^12 ≤ q)
    (hpb : p ∣ block n 2) (hqb : q ∣ block n 2) (he : v p (block n 2) = v q (block n 2)) :
    Test n H (gap p q) p ⌈10^40 * H⌉₊ (H^2 / 10^10) := by
  obtain ⟨hm, hm', hmB, hjB, hB⟩ := TestBound.gap_size h ((Nat.cast_le.mpr hpq.le).trans hq')
  obtain ⟨ha, ha', hs⟩ := TestBound.normalization h hp hpq hq' hd
  have hlp := TestBound.prime_log h hp'
  have hlq := Real.log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr hpq.le)
  have hh := TestBound.pos h
  refine ⟨gap_add p q, hm, hm', hmB, hp.two_le, hjB, hB, ?_, ?_, ?_, ?_, ?_⟩
  · intro u _ _
    exact mul_nonneg ha (sub_nonneg.mpr (v_fac_anti hp hq hpq u))
  · intro u hu _ hu'
    have huH : 10^40 * H ≤ (u : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hu)
    have hu0 : 0 < (u : ℝ) := lt_of_lt_of_le (by positivity) huH
    exact (TestBound.gap_near h hlp ha ha' huH hu').trans
      (gap_lower hp hq ha hs (Nat.cast_pos.mp hu0))
  · intro u hu hn
    have hu0 : 0 < (u : ℝ) := lt_of_lt_of_le (by positivity) hu
    have hp2 : 1/2 ≤ log p := by linarith only [hlp, h.large]
    exact (TestBound.far h hp2 ha ha' hu (Nat.cast_le.mpr (by omega : u ≤ n))).trans
      (gap_lower hp hq ha hs (Nat.cast_pos.mp hu0))
  · intro d hd' hn hdp
    simp only [gap, v_block_early hp hd' hn hpb hdp.le,
      v_block_early hq hd' hn hqb (hdp.le.trans hpq.le), he, sub_self, mul_zero, le_refl]
  · intro d hd' hn
    have hu := v_block_upper hp hd' hn
    have hl := (v_fac_lower hq (by omega : 1 ≤ d)).trans (v_block_lower hq hd' hn)
    have hd0 : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have he' := TestBound.gap_error h hlp hlq ha ha' hd0 (Nat.cast_le.mpr (by omega : d ≤ n))
    calc
      _ ≤ A p q * (((d : ℝ) / ((p : ℝ)-1) + log n / log p) -
          ((d : ℝ) / ((q : ℝ)-1) - (1 + log d / log q))) :=
        mul_le_mul_of_nonneg_left (sub_le_sub hu hl) ha
      _ = A p q * ((d : ℝ) / ((p : ℝ)-1) - d / ((q : ℝ)-1)) +
          A p q * (log n / log p + (1 + log d / log q)) := by ring
      _ ≤ _ := by rw [hs]; exact add_le_add le_rfl he'

end Power373
