module

public import Power373.Base

@[expose] public section

/-! # Error allowances for the binary and two-prime tests

The Legendre errors are small on two separate ranges. Below H^4 the
logarithm costs at most 4 log H. On the remaining range we use log n
and pay for the resulting error from the size of the factorial index.
-/

noncomputable section
open Real
namespace Power373.TestBound

variable {n p q : ℕ} {H : ℝ}

theorem high (h : Big n H) : (10 : ℝ)^100 ≤ H :=
  le_trans (by norm_num) h.high

theorem pos (h : Big n H) : 0 < H :=
  lt_of_lt_of_le (by norm_num) (high h)

theorem two : (1/2 : ℝ) ≤ log 2 := by
  linarith only [Real.log_two_gt_d9]

private theorem scale2 (h : Big n H) : 10^100 * H ≤ H^2 := by
  rw [sq]
  exact mul_le_mul_of_nonneg_right (high h) (pos h).le

private theorem scale3 (h : Big n H) : H^2 ≤ H^3 :=
  pow_le_pow_right₀ (le_trans (by norm_num) (high h)) (by decide)

theorem binary_size (h : Big n H) :
    H ≤ (⌈H⌉₊ : ℝ) ∧ (⌈H⌉₊ : ℝ) ≤ H^2 ∧
    10^6 * (⌈H⌉₊ : ℝ) ≤ 10^9 * H ∧ 10^6 * (2 : ℝ) ≤ 10^9 * H ∧
    10^9 * H ≤ H^3 := by
  have hc := Nat.ceil_lt_add_one (pos h).le
  refine ⟨Nat.le_ceil _, ?_, ?_, ?_, ?_⟩ <;>
    linarith only [hc, high h, scale2 h, scale3 h]

theorem gap_size (h : Big n H) (hp : (p : ℝ) ≤ 10^10 * H) :
    H ≤ (⌈10^40 * H⌉₊ : ℝ) ∧ (⌈10^40 * H⌉₊ : ℝ) ≤ H^2 ∧
    10^6 * (⌈10^40 * H⌉₊ : ℝ) ≤ H^2 / 10^10 ∧
    10^6 * (p : ℝ) ≤ H^2 / 10^10 ∧ H^2 / 10^10 ≤ H^3 := by
  have hc := Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10^40) (pos h).le)
  have hl := Nat.le_ceil (10^40 * H)
  have hc' : 10^6 * (⌈10^40 * H⌉₊ : ℝ) ≤ H^2 / 10^10 := by
    rw [le_div_iff₀ (by norm_num)]
    have hm : (⌈10^40 * H⌉₊ : ℝ) ≤ 2 * 10^40 * H := by
      linarith only [hc, high h]
    calc
      _ ≤ (10^6 * (2 * 10^40 * H)) * 10^10 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) (by norm_num)
      _ = (2 * 10^56) * H := by ring
      _ ≤ 10^100 * H := mul_le_mul_of_nonneg_right (by norm_num) (pos h).le
      _ ≤ _ := scale2 h
  refine ⟨?_, ?_, hc', ?_, ?_⟩ <;>
    linarith only [hc, hl, hp, high h, scale2 h, scale3 h]

/-- Preserve the exact coefficient of the main term in Legendre's formula. -/
theorem normalization (h : Big n H) (hp : p.Prime) (hpq : p < q)
    (hq' : (q : ℝ) ≤ 10^10 * H) (hd : (p : ℝ) + H / 10^12 ≤ q) :
    0 ≤ A p q ∧ A p q ≤ 10^32 * H ∧
      ∀ x : ℝ, A p q * (x / ((p : ℝ)-1) - x / ((q : ℝ)-1)) = x := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpq' : (p : ℝ) < q := by exact_mod_cast hpq
  have hp0 := sub_pos.mpr hp1
  have hq0 := sub_pos.mpr (hp1.trans hpq')
  have hdiff := sub_pos.mpr hpq'
  have ha : A p q = ((p : ℝ)-1) * ((q : ℝ)-1) / (q - (p : ℝ)) := by
    unfold A
    rw [show 1 / ((p : ℝ)-1) - 1 / ((q : ℝ)-1) =
      ((q : ℝ)-p) / (((p : ℝ)-1) * ((q : ℝ)-1)) by field_simp; ring, inv_div]
  rw [ha]
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ hdiff]
    have hh := pos h
    calc
      _ ≤ (10^10 * H) * (10^10 * H) :=
        mul_le_mul (by linarith) (by linarith) hq0.le (by positivity)
      _ = 10^32 * H * (H / 10^12) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · intro x
    field_simp
    ring

theorem prime_log (h : Big n H) (hp : H / 10000 ≤ (p : ℝ)) :
    log H / 2 ≤ log p := by
  have hh := pos h
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le (by positivity) hp
  have hs : H ≤ (p : ℝ)^2 := by
    have hp1 : (10000 : ℝ) ≤ p := by linarith only [hp, high h]
    have ht := mul_le_mul_of_nonneg_left hp1 hp0.le
    nlinarith only [hp, ht]
  have hl := Real.log_le_log hh hs
  rw [Real.log_pow, Nat.cast_ofNat] at hl
  linarith only [hl]

private theorem near_log {u : ℝ} (hu : 0 < u) (hu' : u ≤ H^4) :
    log u ≤ 4 * log H := by
  simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hu hu'

theorem binary_near (h : Big n H) {u : ℝ} (hu : H ≤ u) (hu' : u ≤ H^4) :
    (9/10 : ℝ) * u ≤ u - (1 + log u / log 2) := by
  have hl := near_log ((pos h).trans_le hu) hu'
  have hpos : 0 < log 2 := lt_of_lt_of_le (by norm_num) two
  have hlog : 0 ≤ log H := le_trans (by norm_num) h.large
  have hdiv : log u / log 2 ≤ 8 * log H := by
    rw [div_le_iff₀ hpos]
    linarith only [hl, mul_le_mul_of_nonneg_left two hlog]
  have hl1 : 1 ≤ log H := le_trans (by norm_num) h.large
  have hs : log H ≤ (log H)^2 := by simpa [sq] using mul_le_mul_of_nonneg_left hl1 hlog
  linarith only [hs, h.small, hdiv, hu, hl1]

theorem gap_near (h : Big n H) (hp : log H / 2 ≤ log p)
    (ha : 0 ≤ A p q) (ha' : A p q ≤ 10^32 * H) {u : ℝ}
    (hu : 10^40 * H ≤ u) (hu' : u ≤ H^4) :
    (9/10 : ℝ) * u ≤ u - A p q * (1 + log u / log p) := by
  have hh := pos h
  have hp0 : 0 < log p := by linarith only [hp, h.large]
  have hl := near_log (lt_of_lt_of_le (by positivity) hu) hu'
  have hdiv : log u / log p ≤ 8 := (div_le_iff₀ hp0).mpr (by linarith only [hp, hl])
  have hmul := mul_le_mul_of_nonneg_left hdiv ha
  linarith only [hh, hmul, ha', hu]

theorem far (h : Big n H) {u C x : ℝ} (hx : 1/2 ≤ log x) (hc : 0 ≤ C)
    (hc' : C ≤ 10^32 * H) (hu : H^4 ≤ u) (hu' : u ≤ (n : ℝ)) :
    (1 - 1 / (10000 * H)) * u ≤ u - C * (1 + log u / log x) := by
  have hh := pos h
  have hx0 : 0 < log x := by linarith only [hx]
  have hl := (Real.log_le_log (lt_of_lt_of_le (by positivity) hu) hu').trans_eq h.eq.symm
  have hdiv : log u / log x ≤ 2 * H := by
    rw [div_le_iff₀ hx0]
    linarith only [hl, mul_le_mul_of_nonneg_left hx hh.le]
  rw [show (1 - 1 / (10000 * H)) * u = u - u / (10000 * H) by ring]
  apply sub_le_sub_left
  calc
    _ ≤ 10^32 * H * (3 * H) :=
      (mul_le_mul_of_nonneg_left (show 1 + log u / log x ≤ 3 * H by
        linarith only [hdiv, high h]) hc).trans (mul_le_mul_of_nonneg_right hc' (by positivity))
    _ ≤ _ := by
      rw [le_div_iff₀ (by positivity)]
      apply le_trans _ hu
      have hk : (3 * 10^32 * 10000 : ℝ) ≤ H := le_trans (by norm_num) (high h)
      nlinarith only [mul_le_mul_of_nonneg_right hk (pow_nonneg hh.le 3)]

theorem binary_error (h : Big n H) : log n / log 2 ≤ 10^9 * H / 10^6 := by
  rw [← h.eq, div_le_iff₀ (show 0 < log 2 by linarith only [two])]
  linarith only [mul_le_mul_of_nonneg_left two (pos h).le, pos h]

theorem gap_error (h : Big n H) (hp : log H / 2 ≤ log p) (hq : log p ≤ log q)
    (ha : 0 ≤ A p q) (ha' : A p q ≤ 10^32 * H) {d : ℝ} (hd : 0 < d)
    (hd' : d ≤ (n : ℝ)) :
    A p q * (log n / log p + (1 + log d / log q)) ≤ H^2 / 10^10 / 10^6 := by
  have hh := pos h
  have hp0 : (10 : ℝ)^70 ≤ log p := by linarith only [h.large, hp]
  have hq0 : (0 : ℝ) ≤ log q := le_trans (by norm_num) (hp0.trans hq)
  have hl := (Real.log_le_log hd hd').trans_eq h.eq.symm
  have he : log n / log p + (1 + log d / log q) ≤ H / 10^50 := by
    have h1 : log n / log p ≤ H / 10^70 :=
      by rw [← h.eq]; exact div_le_div_of_nonneg_left hh.le (by norm_num) hp0
    have h2 : log d / log q ≤ H / 10^70 := (div_le_div_of_nonneg_right hl hq0).trans
      (div_le_div_of_nonneg_left hh.le (by norm_num) (hp0.trans hq))
    linarith only [h1, h2, high h]
  calc
    _ ≤ (10^32 * H) * (H / 10^50) :=
      (mul_le_mul_of_nonneg_left he ha).trans (mul_le_mul_of_nonneg_right ha' (by positivity))
    _ ≤ _ := by nlinarith only [sq_nonneg H]

end Power373.TestBound
