module

public import Separated.Base
public import Power373.Height

@[expose] public section

/-! # Choosing two windows at each of two scales -/

noncomputable section
open Real Finset Hickerson Power373
namespace Separated

variable {n : ℕ} {H : ℝ}

theorem large_windows (h : Big n H) (hP : Windows n H) {j M : ℕ} {B : ℝ}
    {F : ℕ → ℝ} (t : Wide n H F j M B) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ B * H / 400 ≤ u ∧ B * H / 400 ≤ v ∧ Cover n ⌊B⌋₊ u v := by
  have hp : 1 ≤ H := by linarith only [h.high]
  have hb : 10 ≤ B := by linarith only [hp, t.hM, t.mB]
  have hlow : 10 ≤ ⌊B⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hhigh : (⌊B⌋₊ : ℝ) ≤ H^4 :=
    ((Nat.floor_le (by linarith : 0 ≤ B)).trans t.Bmax).trans (pow_le_pow_right₀ hp (by decide))
  obtain ⟨u,v,hu,hv,h1,h2,hc⟩ := hP _ hlow hhigh
  have cmp : 3 * B ≤ 4 * (⌊B⌋₊ : ℝ) := by linarith only [hb,Nat.lt_floor_add_one B]
  have prod := mul_le_mul_of_nonneg_right cmp (by linarith only [hp] : 0 ≤ H)
  exact ⟨u,v,hu,hv,by linarith only [h1,prod],by linarith only [h2,prod],hc⟩

theorem medium_windows (h : Big n H) (hP : Windows n H) {p : ℕ}
    (hlo : H / 10000 ≤ (p : ℝ)) (hhi : (p : ℝ) ≤ 10^10 * H) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 10 * (H^2 / 10^10) ≤ r ∧
      10 * (H^2 / 10^10) ≤ s ∧ Cover n p r s := by
  have hh : 1 ≤ H := by linarith only [h.high]
  have ph : (p : ℝ) ≤ H^4 := by
    have h1 : (10 : ℝ)^10 ≤ H := by linarith only [h.high]
    have h3 := pow_le_pow_right₀ hh (show 1 ≤ 3 by decide)
    rw [pow_one] at h3
    rw [show H^4 = H^3 * H by ring]
    exact hhi.trans (mul_le_mul_of_nonneg_right (h1.trans h3) (by linarith))
  have hp : 10 ≤ p := by
    have hp' : (10 : ℝ) ≤ p := by linarith only [h.high,hlo]
    exact_mod_cast hp'
  obtain ⟨r,s,hr,hs,hr',hs',hc⟩ := hP p hp ph
  have prod := mul_le_mul_of_nonneg_right hlo (by linarith only [hh] : 0 ≤ H)
  exact ⟨r,s,hr,hs,by linarith only [hr',prod,sq_nonneg H],
    by linarith only [hs',prod,sq_nonneg H],hc⟩

end Separated
