module

public import Power373.DualReal
public import Power373.Valuation

@[expose] public section

/-! # A separating additive function using two auxiliary primes

Both primes exceed the small factorial cutoff M. The first prime divides
the initial block of length j. The second divides the block of length ⌊B⌋
and controls the gap until the tail estimate is strong enough on its own.
Distinctness of the primes is unnecessary.
-/

noncomputable section
open Real Finset Hickerson
namespace Power373

variable {n : ℕ} {H : ℝ}

namespace Dual

private def combine (F V : ℕ → ℝ) (r s x : ℕ) : ℝ :=
  form (F x) ((r : ℝ) * v r x) ((s : ℝ) * v s x) (V x)

private theorem combine_add {F V : ℕ → ℝ} (hf : IsAdd F) (hv : IsAdd V) (r s : ℕ) :
    IsAdd (combine F V r s) := by
  intro a b ha hb
  unfold combine
  rw [hf a b ha hb, hv a b ha hb, v_add r a b ha hb, v_add s a b ha hb, mul_add, mul_add]
  exact form_add _ _ _ _ _ _ _ _

private theorem fac_pos (hH : 10^6 ≤ H) {F V : ℕ → ℝ} {j M : ℕ} {B : ℝ}
    (hf : Test n H F j M B) (hv : Tail n H M V)
    {r s : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hr' : 100000 * H ≤ (r : ℝ) - 1) (hs' : 100000 * H ≤ (s : ℝ) - 1)
    (u : ℕ) (hu : 2 ≤ u) (hun : u + 2 ≤ n) (hmu : M ≤ u) :
    0 < combine F V r s u.factorial := by
  have hH₀ : 0 < H := by linarith only [hH]
  have hu₀ : 0 < (u : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR := scaled hH₀ hu₀.le hr' (v_fac_upper hr u)
  have hS := scaled hH₀ hu₀.le hs' (v_fac_upper hs u)
  rcases le_total (u : ℝ) (H^4) with hnear | hfar
  · exact near hH hu₀ (hf.near u hmu hun hnear) hR hS (hv.near u hu hun hnear)
  · exact far hH₀ hu₀ (hf.far u hfar hun) hR hS (hv.far u hfar hun)

private theorem block_neg (hH : 10^6 ≤ H) {F V : ℕ → ℝ} {j M : ℕ} {B : ℝ}
    (hb : 2 ≤ B) (hf : Test n H F j M B) (hv : Tail n H M V)
    {r s : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hrj : r ∣ block n j) (hsB : s ∣ block n ⌊B⌋₊)
    (hr' : 10 * B ≤ r) (hs' : B * H / 2000 ≤ s)
    (d : ℕ) (hd : 2 ≤ d) (hdn : 2*d ≤ n) (hjd : j ≤ d) :
    combine F V r s (block n d) < 0 := by
  have hb₀ := zero_lt_two.trans_le hb
  have hb' : 2 ≤ ⌊B⌋₊ := Nat.le_floor (by simpa using hb)
  have hfloor := Nat.floor_le hb₀.le
  obtain ⟨hR, hr₁⟩ := v_repeat hr hf.jmin hjd hdn hrj
  have hub := hf.upper d hd hdn
  rcases le_total d ⌊B⌋₊ with hshort | hlong
  · have hcut : (d : ℝ) ≤ B := (Nat.cast_le.mpr hshort).trans hfloor
    have hR' := hr'.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hr₁)
    exact short hb₀ hcut hub hR' (mul_nonneg (Nat.cast_nonneg _) (v_nonneg s _)) (hv.nonneg _)
  · obtain ⟨hS, hs₁⟩ := v_repeat hs hb' hlong hdn hsB
    have hS' := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) s) hs₁
    have hS'' := (sub_le_sub_left hfloor (d : ℝ)).trans hS
    exact long hH hb₀ (Nat.cast_nonneg d) hf.jB hf.mB hs' hub hR hS' hS'' (hv.lower d hd hdn)

end Dual

/-- The test, tail estimate and two prescribed prime factors yield strict
separation for every factorial of index ≥ M and every block of length ≥ j. -/
theorem separate (h : Big n H) {F : ℕ → ℝ} {j M : ℕ} {B : ℝ}
    (hf : Test n H F j M B) {V : ℕ → ℝ} (hv : Tail n H M V)
    {r s : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hrj : r ∣ block n j) (hsB : s ∣ block n ⌊B⌋₊)
    (hr' : 10 * B ≤ r) (hs' : B * H / 2000 ≤ s) :
    ∃ D, Sep n j M D := by
  have hH : 10^6 ≤ H :=
    (show (10 : ℝ)^6 ≤ 10^200 from pow_le_pow_right₀ (by norm_num) (by decide)).trans h.high
  have hb : 2 ≤ B := by linarith only [hH, hf.hM, hf.mB]
  have hs₀ : 10 * B ≤ s := by
    linarith only [hb, Dual.second_size hH (zero_lt_two.trans_le hb) hs']
  obtain ⟨hmr, hr₁⟩ := Dual.size hH hf.hM hf.mB hr'
  obtain ⟨hms, hs₁⟩ := Dual.size hH hf.hM hf.mB hs₀
  have hpos := Dual.fac_pos hH hf hv hr hs hr₁ hs₁
  have hneg := Dual.block_neg hH hb hf hv hr hs hrj hsB hr' hs'
  refine ⟨Dual.combine F V r s, Dual.combine_add hf.add hv.add r s, ?_, hpos, ?_, hneg⟩
  · intro u hu hun
    rcases lt_or_ge u M with hum | hmu
    · have hur := hum.trans_le (Nat.cast_le.mp hmr)
      have hus := hum.trans_le (Nat.cast_le.mp hms)
      simpa [Dual.combine, Dual.form, v_fac_zero hr hur, v_fac_zero hs hus, hv.low u hum]
        using hf.base u hu hun
    · exact (hpos u hu hun hmu).le
  · intro d hd hdn
    rcases lt_or_ge d j with hdj | hjd
    · exact Dual.form_early (hf.early d hd hdn hdj)
        (mul_nonneg (Nat.cast_nonneg r) (v_nonneg r _))
        (mul_nonneg (Nat.cast_nonneg s) (v_nonneg s _)) (hv.nonneg _)
    · exact (hneg d hd hdn hjd).le

#print axioms separate

end Power373
