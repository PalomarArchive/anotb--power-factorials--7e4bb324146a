module

public import Hickerson.TransferCost
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! The spectral bound enters only at X, X-1. For three consecutive
terms take X=(n-1)^2, so X−1=n(n−2) and the middle term is counted twice.
All other blocks result from concatenating blocks of length two and three. -/

namespace Hickerson

def PairBound : Prop :=
  ∀ (X : ℕ) (_hX : 2 ≤ X) (_hlog : 27 ≤ Real.log ((X - 1 : ℕ) : ℝ)),
  (41 / 300 : ℝ) * Real.log ((X * (X - 1) : ℕ) : ℝ) ≤
    10 + ∑ p ∈ (Finset.range (X+1)).filter (fun p => 5 ≤ p ∧ p.Prime),
      ((loss (padicValNat p (X*(X-1))) : ℝ) / 1000) * Real.log p

namespace Transfer

open Finset

lemma weight_upper {p : ℕ} (hp : 0 < p) :
    256 * Real.log p ≤ (wt p : ℝ) * Real.log 2 := by
  have hl : p ^ 256 < 2 ^ wt p := by
    rw [wt, Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by decide) _
  have hr : (p : ℝ) ^ 256 ≤ 2 ^ wt p := by exact_mod_cast hl.le
  have ht := Real.log_le_log (by positivity) hr
  rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at ht
  exact ht

lemma log_threshold {x : ℕ} (hx : 2^40 ≤ x) : 27 ≤ Real.log (x : ℝ) := by
  have hr : (2 : ℝ) ^ 40 ≤ (x : ℝ) := by exact_mod_cast hx
  have ht := Real.log_le_log (by positivity) hr
  rw [Real.log_pow, Nat.cast_ofNat] at ht
  linarith only [ht, Real.log_two_gt_d9]

lemma pair_weighted (pair : PairBound) {X : ℕ} (hX : 2^40 ≤ X-1) :
    (410 * 256 : ℝ) * Real.log ((X * (X-1) : ℕ) : ℝ) ≤
      3 * (((15 * 1000 * 256 + ∑ p ∈ primes X,
        loss (padicValNat p (X*(X-1))) * wt p : ℕ) : ℝ)) * Real.log 2 := by
  have hs := pair X (by omega) (log_threshold hX)
  let f (p : ℕ) := loss (padicValNat p (X*(X-1)))
  change _ ≤ 10 + ∑ p ∈ primes X, ((f p : ℝ) / 1000) * Real.log p at hs
  have hw :
      (∑ p ∈ primes X, ((f p : ℝ) / 1000) * Real.log p) * (1000 * 256) ≤
      ((∑ p ∈ primes X, f p * wt p : ℕ) : ℝ) * Real.log 2 := by
    rw [sum_mul, Nat.cast_sum, sum_mul]
    refine sum_le_sum fun p hp => ?_
    have h := (mem_primes.mp hp).2.2.pos
    have h' := mul_le_mul_of_nonneg_left (weight_upper h) (Nat.cast_nonneg (α := ℝ) (f p))
    rw [Nat.cast_mul]
    linarith only [h']
  change _ ≤ 3 * ((15 * 1000 * 256 + ∑ p ∈ primes X, f p * wt p : ℕ) : ℝ) * Real.log 2
  rw [Nat.cast_add]
  norm_num only [Nat.cast_mul, Nat.cast_ofNat] at hs ⊢
  linarith only [hs, hw, Real.log_two_gt_d9]

/-- Support may be wider than the short pair itself, but all prime factors are
known to be at most b. A repeated middle term can only reduce the charge. -/
lemma pair_price {n d X r b : ℕ} (hW : X * (X-1) = block n d * r)
    (hWpos : 0 < X * (X-1)) (hr : r ∣ block n d)
    (hd : d ≤ 3) (hb : ∀ p, p.Prime → p ∣ block n d → p ≤ b) :
    (∑ p ∈ primes X, loss (padicValNat p (X*(X-1))) * wt p) ≤ price n d b := by
  let f (p : ℕ) := loss (padicValNat p (X*(X-1))) * wt p
  have hsupp (p : ℕ) (hp : p.Prime) (h : p ∣ X * (X-1)) : p ∣ block n d := by
    rw [hW, hp.dvd_mul] at h
    exact h.elim id (fun h' => h'.trans hr)
  have hkeep (p : ℕ) (hp : p ∈ primes X) (h : f p ≠ 0) : p ≤ b := by
    have hp' := (mem_primes.mp hp).2.2
    apply hb p hp'
    apply hsupp p hp'
    by_contra h'
    apply h
    unfold f
    rw [padicValNat.eq_zero_of_not_dvd h', loss_zero, zero_mul]
  have hsubset : (primes X).filter (fun p => p ≤ b) ⊆ primes b := by
    intro p hp
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hp
    exact mem_primes.mpr ⟨h₂, (mem_primes.mp h₁).2⟩
  change ∑ p ∈ primes X, f p ≤ _
  rw [← sum_filter_of_ne hkeep]
  refine (sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => Nat.zero_le _)).trans ?_
  unfold price
  refine sum_le_sum fun p hp => ?_
  obtain ⟨_, hp5, hprime⟩ := mem_primes.mp hp
  let _ : Fact p.Prime := ⟨hprime⟩
  unfold f
  rw [charge, ite_eq_left (by omega : d ≤ p)]
  apply Nat.mul_le_mul_right
  by_cases hpW : p ∣ X * (X-1)
  · have hpB := hsupp p hprime hpW
    have hn : block n d ≠ 0 := fun he => by rw [hW, he, zero_mul] at hWpos; omega
    have hr' : r ≠ 0 := fun he => by rw [hW, he, mul_zero] at hWpos; omega
    have hval := (dvd_iff_padicValNat_ne_zero hn).mp hpB
    rw [hW, padicValNat.mul hn hr']
    exact loss_antitone hval (Nat.le_add_right _ _)
  · rw [padicValNat.eq_zero_of_not_dvd hpW, loss_zero]
    exact Nat.zero_le _

def Envelope (n d b : ℕ) : Prop :=
  ∃ W : ℕ, block n d ∣ W ∧ (n-d) ^ (s d) ≤ W ∧
    (410 * 256 : ℝ) * Real.log (W : ℝ) ≤ 3 * (total n d b : ℝ) * Real.log 2

lemma pair_envelope (pair : PairBound) {n d X r b : ℕ} (hX : 2^40 ≤ X-1)
    (hW : X * (X-1) = block n d * r) (hr : r ∣ block n d)
    (hmin : (n-d) ^ (s d) ≤ X * (X-1))
    (hd : 2 ≤ d) (hd' : d ≤ 3)
    (hb : ∀ p, p.Prime → p ∣ block n d → p ≤ b) :
    Envelope n d b := by
  refine ⟨X*(X-1), ⟨r, hW⟩, hmin, (pair_weighted pair hX).trans ?_⟩
  have hp := pair_price hW (Nat.mul_pos (by omega) (by omega)) hr hd' hb
  have ht : 15 * 1000 * 256 + (∑ p ∈ primes X, loss (padicValNat p (X*(X-1))) * wt p)
      ≤ total n d b := by
    unfold total s
    omega
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) (by norm_num)) h2

lemma two_envelope (pair : PairBound) {n b : ℕ} (hn : 2^40 ≤ n-2)
    (hb : ∀ p, p.Prime → p ∣ block n 2 → p ≤ b) :
    Envelope n 2 b := by
  refine pair_envelope (X := n) (r := 1) pair (by omega)
    (by rw [block_two, mul_one]) (one_dvd _) ?_ (by decide) (by decide) hb
  rw [show s 2 = 2 by rfl, pow_two]
  exact Nat.mul_le_mul (by omega) (by omega)

lemma three_envelope (pair : PairBound) {n b : ℕ} (hn : 2^40 ≤ n-3)
    (hb : ∀ p, p.Prime → p ∣ block n 3 → p ≤ b) :
    Envelope n 3 b := by
  have hsq : (n-1)^2 - 1 = n * (n-2) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n-2, by omega⟩
    rw [Nat.add_sub_cancel, show k+2-1=k+1 by omega]
    have hx : (k+1)^2 = (k+2)*k+1 := by ring
    rw [hx, Nat.add_sub_cancel]
  have hW : (n-1)^2 * ((n-1)^2-1) = block n 3 * (n-1) := by
    rw [hsq, block_three, pow_two]
    ac_rfl
  refine pair_envelope (X := (n-1)^2) (r := n-1) pair ?_ hW ?_ ?_
    (by decide) (by decide) hb
  · rw [hsq]
    exact (show 2^40 ≤ n by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  · rw [block_three]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · rw [hsq, show s 3 = 4 by rfl, show (4:ℕ)=2+2 by rfl, pow_add]
    refine Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) ?_
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)

lemma join_envelopes {n d b : ℕ} (hn : 2^40 ≤ n-(2+d))
    (h₁ : Envelope n 2 b) (h₂ : Envelope (n-2) d b) : Envelope n (2+d) b := by
  obtain ⟨X, hX, hXmin, hlogX⟩ := h₁
  obtain ⟨Y, hY, hYmin, hlogY⟩ := h₂
  have hXpos : 0 < X := (pow_pos (by omega : 0 < n-2) _).trans_le hXmin
  have hYpos : 0 < Y := (pow_pos (by omega : 0 < n-2-d) _).trans_le hYmin
  refine ⟨X*Y, ?_, ?_, ?_⟩
  · rw [block_add]
    exact Nat.mul_dvd_mul hX hY
  · have hs : s (2+d) = s 2 + s d := by unfold s; omega
    rw [hs, pow_add, ← Nat.sub_sub]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega) _).trans hXmin) hYmin
  · rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have ht := total_add (n := n) (d := d) (b := b) (by omega)
    have htr : (total n 2 b : ℝ) + total (n-2) d b ≤ total n (2+d) b := by
      exact_mod_cast ht
    have hl := mul_le_mul_of_nonneg_right htr (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    linarith only [hlogX, hlogY, hl]

theorem envelope (pair : PairBound) {n d b : ℕ} (hn : 2^40 ≤ n-d)
    (hd : 2 ≤ d) (hb : ∀ p, p.Prime → p ∣ block n d → p ≤ b) : Envelope n d b := by
  induction d using Nat.strong_induction_on generalizing n with
  | h d ih =>
    by_cases hd₂ : d = 2
    · subst d
      exact two_envelope pair hn hb
    by_cases hd₃ : d = 3
    · subst d
      exact three_envelope pair hn hb
    obtain ⟨e, rfl⟩ : ∃ e, d = 2+e := ⟨d-2, by omega⟩
    rw [block_add] at hb
    apply join_envelopes hn
    · apply two_envelope pair (by omega)
      exact fun p hp hpB => hb p hp (dvd_mul_of_dvd_left hpB _)
    · apply ih e (by omega) (by omega) (by omega)
      exact fun p hp hpB => hb p hp (dvd_mul_of_dvd_right hpB _)

end Transfer
end Hickerson
