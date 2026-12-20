module

public import Hickerson.TransferAnalytic
public import Hickerson.TransferStirling
public import Hickerson.ThetaTable

@[expose] public section

/-! Compare the spectral bound with the forced factorial and with the block
itself. Both comparisons use integer units of 1/256 bit. -/

namespace Hickerson
namespace Transfer

lemma unscale {u v : ℕ} (h : (u : ℝ) * Real.log 2 ≤ (v : ℝ) * Real.log 2) : u ≤ v :=
  Nat.cast_le.mp ((mul_le_mul_iff_of_pos_right (Real.log_pos (by norm_num : (1:ℝ) < 2))).mp h)

lemma scaled_exp {W k C : ℕ} (hpow : 2^k ≤ W)
    (hlog : (410 * 256 : ℝ) * Real.log (W : ℝ) ≤ 3 * (C : ℝ) * Real.log 2) :
    410 * 256 * k ≤ 3 * C := by
  have hpowR : (2 : ℝ)^k ≤ W := by exact_mod_cast hpow
  have hz := Real.log_le_log (by positivity) hpowR
  rw [Real.log_pow] at hz
  apply unscale
  norm_num only [Nat.cast_mul, Nat.cast_ofNat]
  linarith only [hz, hlog]

end Transfer

open Transfer

/-- Range restrictions for every bracket a ≤ m ≤ b. -/
theorem Case.admissible {n d m : ℕ} {l : List ℕ} (h : Case n d m l)
    (hn : 2^41 ≤ n) (hm : 128 ≤ m) (hd : d ≤ Nat.log2 m + 1) (pair : PairBound) :
    Admissible n d m := by
  intro a b ha ha' hb
  rw [Nat.log2_eq_log_two] at hd
  have hlogm := Nat.log_lt_self 2 (show m ≠ 0 by omega)
  have hnm := h.hnm
  have hn2 : 2^40 ≤ n-d := by omega
  obtain ⟨W, hdvd, hpow, hlog⟩ := envelope (b := b) pair hn2 h.hd
    (fun _ hp hpB => (h.le_of_prime_dvd hp hpB).trans hb)
  have hc := total_le_cost h ha' hb (by omega)
  constructor
  · have hh : a.factorial ≤ W := Nat.le_of_dvd
      ((pow_pos (by omega : 0 < n-d) (s d)).trans_le hpow) ((h.lowDvd ha').trans hdvd)
    have hf : 0 < (a.factorial : ℝ) := by exact_mod_cast a.factorial_pos
    have hf' := Real.log_le_log hf (Nat.cast_le.mpr hh)
    have hfact := transfer_log_fact a ha
    refine le_trans ?_ (Nat.mul_le_mul_left 3 hc)
    apply unscale
    norm_num only [Nat.cast_mul, Nat.cast_ofNat] at hfact ⊢
    linarith only [hlog, hf', hfact]
  · let q := 3 * cost a b d / (410 * 256 * s d)
    by_contra! hbig
    have hbig' : 2^(q+1) * 2 ≤ n := by
      rw [← pow_succ, show q+1+1 = budget a b d by unfold budget; dsimp [q]; omega]
      exact hbig
    have hhalf : 2^(q+1) ≤ n-d := by omega
    have hpw := (Nat.pow_le_pow_left hhalf (s d)).trans hpow
    rw [← pow_mul] at hpw
    have hupper := (scaled_exp hpw hlog).trans (Nat.mul_le_mul_left 3 hc)
    rw [Nat.mul_comm (q+1) (s d), ← Nat.mul_assoc] at hupper
    have hs : 0 < 410 * 256 * s d := by have := h.hd; unfold s; omega
    exact (Nat.not_lt.mpr hupper) (Nat.lt_mul_div_succ _ hs)

set_option exponentiation.threshold 1350 in
/-- When the largest factorial is small, apply just the first adjacent pair. -/
theorem Case.smallBound {n d m : ℕ} {l : List ℕ} (h : Case n d m l)
    (hm : m < 128) (pair : PairBound) : n < 2^1350 := by
  by_contra! hn
  have hd := h.hd
  have hh : block n 2 ∣ block n d := by
    have he := block_add n 2 (d-2)
    rw [show 2+(d-2)=d by omega] at he
    rw [he]
    exact dvd_mul_right _ _
  obtain ⟨W, _, hpow, hlog⟩ := two_envelope (n := n) (b := 127) pair (by omega)
    (fun _ hp hpB => (h.le_of_prime_dvd hp (hpB.trans hh)).trans (by omega))
  have hpw := (Nat.pow_le_pow_left (show 2^1349 ≤ n-2 by omega) (s 2)).trans hpow
  rw [← pow_mul] at hpw
  have hc := scaled_exp hpw hlog
  have ht : T 127 ≤ 50000 := by
    rw [T_eq_fastT 127 (by decide)]
    decide +kernel
  have hpr := price_cap (n := n) (d := 2) (b := 127) (by decide)
  unfold total at hc
  rw [show s 2 = 2 by rfl] at hc
  omega


end Hickerson
