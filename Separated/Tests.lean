module

public import Separated.Base
public import Power373.Tests

@[expose] public section

/-! # Binary and two-prime tests for blocks with variable endpoints

All blocks contain n and n-1. When the block has length at most p,
a hit in this common pair rules out any other multiple of p.
The endpoint k contributes at most 2H to the logarithmic errors. -/

noncomputable section
open Real Hickerson Hickerson.Transfer Power373
namespace Separated

variable {n k d p q : ℕ} {H : ℝ}

private theorem tests_log (h : Big n H) (hs : Span n k d) : log k ≤ 2 * H := by
  have hn := h.hn
  have hk : 0 < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) hs.left)
  have hkn : k ≤ n^2 := hs.right.le.trans (by
    rw [sq]
    exact Nat.mul_le_mul_right n (by omega))
  have hl := Real.log_le_log hk (show (k : ℝ) ≤ (n : ℝ)^2 by exact_mod_cast hkn)
  rwa [Real.log_pow, Nat.cast_ofNat, ← h.eq] at hl

/-- Cut off the terms above n, then use the fixed-endpoint lemma below n. -/
private theorem tests_early (hp : p.Prime) (hs : Span n k d)
    (hf : p ∣ block n 2) (hle : d ≤ p) : v p (block k d) = v p (block n 2) := by
  obtain ⟨hl, _, hd, hk, hm⟩ := hs
  have he : k - (k-n) = n := by omega
  have htop : ¬p ∣ block k (k-n) := by
    intro ht
    have h₁ := hits_pos (by omega : 2 ≤ n) hp hf
    have h₂ := hits_pos (by omega : k-n ≤ k) hp ht
    have hu := hits_le (n := k) (d := k-n+2) (by omega) hp.pos
    rw [Nat.div_eq_of_lt (by omega : k-n+2-1 < p), hits_add, he] at hu
    omega
  have hspl := block_add k (k-n) (d-(k-n))
  rw [Nat.add_sub_of_le (by omega : k-n ≤ d), he] at hspl
  have hz : v p (block k (k-n)) = 0 := by
    rw [v, Nat.factorization_eq_zero_of_not_dvd htop, Nat.cast_zero]
  rw [hspl, v_add p _ _ (block_ne (by omega)) (block_ne (by omega)), hz, zero_add]
  exact v_block_early hp (by omega) (by omega) hf (by omega)

private theorem tests_gap_error (h : Big n H) (hs : Span n k d)
    (hp : log H / 2 ≤ log p) (hq : log p ≤ log q)
    (ha : 0 ≤ A p q) (ha' : A p q ≤ 10^32 * H) :
    A p q * (log k / log p + (1 + log d / log q)) ≤ H^2 / 10^10 / 10^7 := by
  have hh := TestBound.pos h
  have hk := tests_log h hs
  obtain ⟨_, hn, hd, hdk, _⟩ := hs
  have hd0 : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl := (Real.log_le_log hd0 (Nat.cast_le.mpr (by omega : d ≤ n))).trans_eq h.eq.symm
  have hp0 : (10 : ℝ)^70 ≤ log p := by linarith only [h.large, hp]
  have hp' : 0 ≤ log p := le_trans (by norm_num) hp0
  have he : log k / log p + (1 + log d / log q) ≤ H / 10^50 := by
    have h₁ : log k / log p ≤ 2 * H / 10^70 :=
      (div_le_div_of_nonneg_right hk hp').trans
        (div_le_div_of_nonneg_left (by positivity) (by norm_num) hp0)
    have h₂ : log d / log q ≤ H / 10^70 :=
      (div_le_div_of_nonneg_right hl (hp'.trans hq)).trans
        (div_le_div_of_nonneg_left hh.le (by norm_num) (hp0.trans hq))
    linarith only [h₁, h₂, TestBound.high h]
  calc
    _ ≤ (10^32 * H) * (H / 10^50) :=
      (mul_le_mul_of_nonneg_left he ha).trans (mul_le_mul_of_nonneg_right ha' (by positivity))
    _ ≤ _ := by nlinarith only [sq_nonneg H]

theorem wide_binary (h : Big n H) : Wide n H (v 2) 2 ⌈H⌉₊ (10^9 * H) := by
  refine ⟨binary_test h, ?_, ?_, ?_⟩
  · linarith only [Nat.ceil_lt_add_one (TestBound.pos h).le, TestBound.high h]
  · intro k d hs hd
    exact False.elim (hd.not_ge hs.two)
  · intro k d hs
    have hv := v_block_upper Nat.prime_two hs.two hs.length
    norm_num at hv
    refine hv.trans (add_le_add le_rfl ?_)
    rw [div_le_iff₀ (show 0 < log 2 by linarith only [TestBound.two])]
    linarith only [tests_log h hs, mul_le_mul_of_nonneg_left TestBound.two (TestBound.pos h).le,
      TestBound.pos h]

theorem wide_diff (h : Big n H) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hp' : H / 10000 ≤ (p : ℝ)) (hq' : (q : ℝ) ≤ 10^10 * H)
    (hd : (p : ℝ) + H / 10^12 ≤ q)
    (hpb : p ∣ block n 2) (hqb : q ∣ block n 2) (he : v p (block n 2) = v q (block n 2)) :
    Wide n H (gap p q) p ⌈10^40 * H⌉₊ (H^2 / 10^10) := by
  refine ⟨diff_test h hp hq hpq hp' hq' hd hpb hqb he, ?_, ?_, ?_⟩
  · have hh := TestBound.pos h
    have hc := Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10^40) hh.le)
    have ht : 10^100 * H ≤ H^2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (TestBound.high h) hh.le
    have hm : (⌈10^40 * H⌉₊ : ℝ) ≤ 2 * 10^40 * H := by
      linarith only [hc, TestBound.high h]
    rw [le_div_iff₀ (by norm_num)]
    calc
      _ ≤ (10^8 * (2 * 10^40 * H)) * 10^10 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) (by norm_num)
      _ = (2 * 10^58) * H := by ring
      _ ≤ 10^100 * H := mul_le_mul_of_nonneg_right (by norm_num) hh.le
      _ ≤ _ := ht
  · intro k d hs hdp
    simp only [gap, tests_early hp hs hpb hdp.le,
      tests_early hq hs hqb (hdp.le.trans hpq.le), he, sub_self, mul_zero, le_refl]
  · intro k d hs
    obtain ⟨ha, ha', hnorm⟩ := TestBound.normalization h hp hpq hq' hd
    have hlp := TestBound.prime_log h hp'
    have hlq := Real.log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr hpq.le)
    have hu := v_block_upper hp hs.two hs.length
    have hl := (v_fac_lower hq (le_trans (by decide : 1 ≤ 2) hs.two)).trans
      (v_block_lower hq hs.two hs.length)
    have herr := tests_gap_error h hs hlp hlq ha ha'
    calc
      _ ≤ A p q * (((d : ℝ) / ((p : ℝ)-1) + log k / log p) -
          ((d : ℝ) / ((q : ℝ)-1) - (1 + log d / log q))) :=
        mul_le_mul_of_nonneg_left (sub_le_sub hu hl) ha
      _ = A p q * ((d : ℝ) / ((p : ℝ)-1) - d / ((q : ℝ)-1)) +
          A p q * (log k / log p + (1 + log d / log q)) := by ring
      _ ≤ _ := by rw [hnorm]; exact add_le_add le_rfl herr

end Separated
