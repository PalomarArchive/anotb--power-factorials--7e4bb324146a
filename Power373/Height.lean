module

public import Power373.Base
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-! # An explicit, exponent-independent height threshold -/

noncomputable section
open Filter Real Finset Hickerson
namespace Power373

private theorem fourth (x : ℝ) (hx : 0 ≤ x) : x^4 ≤ 24 * exp x := by
  have h := Real.pow_div_factorial_le_exp x hx 4
  norm_num [Nat.factorial] at h
  linarith

private theorem seventh (x : ℝ) (hx : 0 ≤ x) : x^7 ≤ 5040 * exp x := by
  have h := Real.pow_div_factorial_le_exp x hx 7
  norm_num [Nat.factorial] at h
  linarith

theorem big_of_log {n : ℕ} (hn : 4 ≤ n) (h : (10 : ℝ)^100 ≤ log (log n)) :
    Big n (log n) := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hp := Real.log_pos hn'
  have hl : 0 ≤ log (log n) := le_trans (by norm_num) h
  have h2 := pow_le_pow_left₀ (by norm_num) h 2
  have h4 := fourth (log (log n)) hl
  rw [exp_log hp] at h4
  have hmax : (10 : ℝ)^100 * log (log n)^2 ≤ log n := by
    have hmul := mul_le_mul_of_nonneg_right (show 24 * (10 : ℝ)^100 ≤ log (log n)^2 by
      linarith only [h2]) (sq_nonneg (log (log n)))
    linarith only [h4, hmul]
  have high : (10 : ℝ)^200 ≤ log n := by
    linarith only [h2, hmax]
  refine ⟨rfl, high, h, hmax, ?_, hn⟩
  have hb := seventh (log n) hp.le
  rw [exp_log (zero_lt_one.trans hn')] at hb
  have hmul := mul_le_mul_of_nonneg_right (show 10080 ≤ log n by linarith only [high])
    (show 0 ≤ (log n)^6 by positivity)
  linarith only [hb, hmul]

theorem eventually_big : ∀ᶠ n : ℕ in atTop, Big n (log n) := by
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 4,
    (Real.tendsto_log_atTop.comp hl).eventually (eventually_ge_atTop ((10 : ℝ)^100))]
    with n hn h
  exact big_of_log hn h

variable {n : ℕ} {H : ℝ}

/-- The second auxiliary prime can be chosen at the integer part of B. -/
theorem next_prime (h : Big n H) (hP : Prefix n H) {j M : ℕ} {B : ℝ}
    {F : ℕ → ℝ} (t : Test n H F j M B) :
    ∃ s : ℕ, s.Prime ∧ s ∣ block n ⌊B⌋₊ ∧ B * H / 2000 ≤ s := by
  have hp : 1 ≤ H := by linarith only [h.high]
  have hb : 10 ≤ B := by linarith only [hp, t.hM, t.mB]
  have hlow : 2 ≤ ⌊B⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hhigh : (⌊B⌋₊ : ℝ) ≤ H^4 :=
    ((Nat.floor_le (by linarith : 0 ≤ B)).trans t.Bmax).trans (pow_le_pow_right₀ hp (by decide))
  obtain ⟨s, hs, hd, hsize⟩ := hP ⌊B⌋₊ hlow hhigh
  refine ⟨s, hs, hd, ?_⟩
  have cmp : B ≤ 2 * (⌊B⌋₊ : ℝ) := by linarith only [hb, Nat.lt_floor_add_one B]
  have hh : 0 ≤ H := by linarith
  linarith only [hsize, mul_le_mul_of_nonneg_right cmp hh,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) ⌊B⌋₊) hh]

theorem second_prime (h : Big n H) (hP : Prefix n H) {p : ℕ} (hp : p.Prime)
    (hlo : H / 10000 ≤ (p : ℝ)) (hhi : (p : ℝ) ≤ 10^10 * H) :
    ∃ r : ℕ, r.Prime ∧ r ∣ block n p ∧ 10 * (H^2 / 10^10) ≤ r := by
  have hh : 1 ≤ H := by linarith only [h.high]
  have ph : (p : ℝ) ≤ H^4 := by
    have h1 : (10 : ℝ)^10 ≤ H := by linarith only [h.high]
    have h3 := pow_le_pow_right₀ hh (show 1 ≤ 3 by decide)
    rw [pow_one] at h3
    rw [show H^4 = H^3 * H by ring]
    exact hhi.trans (mul_le_mul_of_nonneg_right (h1.trans h3) (by linarith))
  obtain ⟨r, hr, hd, hsize⟩ := hP p hp.two_le ph
  refine ⟨r, hr, hd, ?_⟩
  linarith only [hsize, mul_le_mul_of_nonneg_right hlo (by linarith : 0 ≤ H), sq_nonneg H]

end Power373
