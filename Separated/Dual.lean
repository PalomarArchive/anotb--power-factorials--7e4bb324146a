module

public import Separated.Base
public import Power373.Valuation

@[expose] public section

/-! # An additive separation for blocks with a common pair

Each cover supplies two primes, either of which may occur in a given
block. The first pair is charged at its combined density on long blocks,
up to two units of rounding error. The second pair pays those two units
and the remaining errors. The four primes need not be distinct.
-/

noncomputable section
open Real Finset Hickerson Power373
namespace Separated

variable {n : ℕ} {H : ℝ}

private def charge (a : ℝ) (r s t u m : ℕ) : ℝ :=
  a * (v r m + v s m) + 4 * a * (v t m + v u m)

private def form (F V : ℕ → ℝ) (a e : ℝ) (r s t u m : ℕ) : ℝ :=
  F m - charge a r s t u m - (1-e) * V m

private theorem form_add {F V : ℕ → ℝ} (hf : IsAdd F) (hv : IsAdd V)
    (a e : ℝ) (r s t u : ℕ) : IsAdd (form F V a e r s t u) := by
  intro x y hx hy
  unfold form charge
  rw [hf x y hx hy, hv x y hx hy, v_add r x y hx hy, v_add s x y hx hy,
    v_add t x y hx hy, v_add u x y hx hy]
  ring

private theorem secondary_size {a x : ℝ} (hH : 10^6 ≤ H) (ha : 1 ≤ a)
    (hp : 2500 * a * H ≤ x) : 10^7 * a ≤ x ∧ 2000 * a * H ≤ x-1 := by
  have h := mul_le_mul_of_nonneg_left hH (zero_le_one.trans ha)
  constructor <;> linarith only [h, ha, hp]

private theorem density {a x : ℝ} (ha : 0 < a) (hp : 10^7 * a ≤ x) :
    a / x ≤ 1 / 10^7 := by
  rw [div_le_iff₀ (by linarith only [ha, hp] : 0 < x)]
  linarith only [hp]

/-- The first pair contributes its density, with a small Legendre correction. -/
private theorem first_fac {a : ℝ} {p : ℕ} (hp : p.Prime) (m : ℕ)
    (hH : 0 < H) (ha : 0 < a) (hp' : 10^7 * a ≤ p) (hHp : H ≤ (p : ℝ)-1) :
    a * v p m.factorial ≤ a / p * m + 1 / 10000 * ((m : ℝ) / H) := by
  have hp₁ : 0 < (p : ℝ) - 1 := hH.trans_le hHp
  have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hfrac : a / p ≤ 1 / 10000 := (density ha hp').trans (by norm_num)
  calc
    _ ≤ a * ((m : ℝ) / (p-1 : ℝ)) := mul_le_mul_of_nonneg_left (v_fac_upper hp m) ha.le
    _ = a / p * m + a / p * ((m : ℝ) / (p-1 : ℝ)) := by field_simp; ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul hfrac
      (div_le_div_of_nonneg_left (Nat.cast_nonneg m) hH hHp) (by positivity) (by norm_num))

private theorem second_fac {a : ℝ} {p : ℕ} (hp : p.Prime) (m : ℕ)
    (hH : 0 < H) (ha : 0 < a) (hHp : 2000 * a * H ≤ (p : ℝ)-1) :
    4 * a * v p m.factorial ≤ 1 / 500 * ((m : ℝ) / H) := by
  calc
    _ ≤ 4 * a * ((m : ℝ) / (p-1 : ℝ)) :=
      mul_le_mul_of_nonneg_left (v_fac_upper hp m) (by positivity)
    _ ≤ 4 * a * ((m : ℝ) / (2000 * a * H)) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by positivity) hHp) (by positivity)
    _ = _ := by field_simp; ring

private theorem short_fac {f c w e x : ℝ} (hH : 1 ≤ H) (hx : 0 < x)
    (he : 0 ≤ e) (he' : e ≤ 2 / 10^7) (hf : 9/10 * x ≤ f)
    (hc : c ≤ e*x + 1/200 * (x/H)) (hw : w ≤ x/100) (hw₀ : 0 ≤ w) :
    0 < f-c-(1-e)*w := by
  have hd := div_le_self hx.le hH
  have hmul := mul_le_mul_of_nonneg_right he' hx.le
  linarith only [hf, hc, hw, hx, hd, hmul, mul_nonneg he hw₀]

private theorem long_fac {f c w e x : ℝ} (hH : 0 < H) (hx : 0 < x)
    (he' : e ≤ 2 / 10^7) (hf : (1 - 1 / (10000 * H)) * x ≤ f)
    (hc : c ≤ e*x + 1/200 * (x/H)) (hw : w ≤ (1 - 1 / (100 * H)) * x) :
    0 < f-c-(1-e)*w := by
  have hd := div_pos hx hH
  have hf' : x - 1 / 10000 * (x/H) ≤ f := by
    refine le_trans (le_of_eq ?_) hf
    field_simp
  have hw' : w ≤ x - 1 / 100 * (x/H) := by
    refine hw.trans (le_of_eq ?_)
    field_simp
  have hmul := mul_le_mul_of_nonneg_left hw' (show 0 ≤ 1-e by linarith only [he'])
  linarith only [hf', hc, hmul, hd, mul_le_mul_of_nonneg_right he' hd.le]

private theorem cover_hit {j p q k d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hc : Cover n j p q) (hkd : Span n k d) (hd : j ≤ d) :
    1 ≤ v p (block k d) + v q (block k d) := by
  have hne := Transfer.block_ne (show d ≤ k by have := hkd.length; omega)
  rcases hc k d hkd hd with h | h
  · exact (v_one_of_dvd hp hne h).trans (le_add_of_nonneg_right (v_nonneg _ _))
  · exact (v_one_of_dvd hq hne h).trans (le_add_of_nonneg_left (v_nonneg _ _))

/-- Every block of length d contains at least ⌊d/p⌋ multiples of p. -/
private theorem full_floor {p k d : ℕ} (hp : p.Prime) (hkd : Span n k d)
    {a : ℝ} (ha : 0 < a) :
    a / p * d - a ≤ a * v p (block k d) := by
  have hfac : ((d / p : ℕ) : ℝ) ≤ v p d.factorial := by
    apply Nat.cast_le.mpr
    exact (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero d)).mp
      (pow_div_dvd_factorial d p hp)
  have hv := hfac.trans (v_block_lower hp hkd.two hkd.length)
  have hd : (d : ℝ) ≤ (p : ℝ) * (((d / p : ℕ) : ℝ) + 1) := by
    exact_mod_cast (Nat.lt_mul_div_succ d hp.pos).le
  have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hdiv : (d : ℝ) / p ≤ v p (block k d) + 1 :=
    (div_le_iff₀' hp₀).mpr
      (hd.trans (mul_le_mul_of_nonneg_left (add_le_add hv le_rfl) hp₀.le))
  calc
    _ = a * ((d : ℝ) / p - 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hdiv]) ha.le

private theorem charge_block {a e B : ℝ} {j r s t u k d : ℕ}
    (ha : 0 < a) (hB : B = 10^6 * a)
    (he : e = a / r + a / s) (he' : e ≤ 2 / 10^7)
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime)
    (hj : Cover n j r s) (hb : Cover n ⌊B⌋₊ t u) (hkd : Span n k d) (hd : j ≤ d) :
    e * d + 4 / 5 * a ≤ charge a r s t u (block k d) := by
  unfold charge
  rcases le_total d ⌊B⌋₊ with hshort | hlong
  · have hcut : (d : ℝ) ≤ B := (Nat.cast_le.mpr hshort).trans
      (Nat.floor_le (by linarith only [ha, hB]))
    have he₁ := mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg d)
    have hr₁ := mul_le_mul_of_nonneg_left (cover_hit hr hs hj hkd hd) ha.le
    have ht₁ := mul_nonneg (show 0 ≤ 4*a by positivity)
      (add_nonneg (v_nonneg t (block k d)) (v_nonneg u (block k d)))
    linarith only [hcut, hB, he₁, hr₁, ht₁]
  · have ht₁ := mul_le_mul_of_nonneg_left (cover_hit ht hu hb hkd hlong)
      (show 0 ≤ 4*a by positivity)
    rw [he]
    linarith only [full_floor hr hkd ha, full_floor hs hkd ha, ht₁, ha]

/-- The two covers and the weighted tail give a common additive function
for all block endpoints, with strict signs beyond their respective cutoffs. -/
theorem separate (h : Big n H) {F V : ℕ → ℝ} {j M : ℕ} {B : ℝ}
    (hf : Wide n H F j M B) (hv : WideTail n H M V)
    {r s t u : ℕ} (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime)
    (hj : Cover n j r s) (hb : Cover n ⌊B⌋₊ t u)
    (hr' : 10*B ≤ r) (hs' : 10*B ≤ s) (ht' : B*H/400 ≤ t) (hu' : B*H/400 ≤ u) :
    ∃ G, Separation n j M G := by
  have hH : 10^6 ≤ H :=
    (show (10 : ℝ)^6 ≤ 10^200 from pow_le_pow_right₀ (by norm_num) (by decide)).trans h.high
  have hH₀ : 0 < H := by linarith only [hH]
  let a := B / 10^6
  let e : ℝ := a / r + a / s
  have hB : B = 10^6 * a := by dsimp [a]; ring
  have hM : 100 * (M : ℝ) ≤ a := by linarith only [hf.tiny, hB]
  have ha₁ : 1 ≤ a := by linarith only [hM, hf.hM, hH]
  have ha : 0 < a := zero_lt_one.trans_le ha₁
  have hr₁ : 10^7 * a ≤ r := by linarith only [hB, hr']
  have hs₁ : 10^7 * a ≤ s := by linarith only [hB, hs']
  obtain ⟨ht₁, ht₂⟩ := secondary_size (x := t) hH ha₁ (by rw [hB] at ht'; linarith only [ht'])
  obtain ⟨hu₁, hu₂⟩ := secondary_size (x := u) hH ha₁ (by rw [hB] at hu'; linarith only [hu'])
  have he : 0 ≤ e := by dsimp [e]; positivity
  have he' : e ≤ 2 / 10^7 := by
    dsimp [e]
    linarith only [density ha hr₁, density ha hs₁]
  have hcoef : 0 ≤ 1-e := by linarith only [he']
  have facPos (m : ℕ) (hm : 2 ≤ m) (hmn : m + 2 ≤ n) (hMm : M ≤ m) :
      0 < form F V a e r s t u m.factorial := by
    have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr₂ : H ≤ (r : ℝ)-1 := by linarith only [hr₁, hM, hf.hM, hH]
    have hs₂ : H ≤ (s : ℝ)-1 := by linarith only [hs₁, hM, hf.hM, hH]
    have hcost : charge a r s t u m.factorial ≤ e*m + 1/200 * ((m : ℝ)/H) := by
      unfold charge
      dsimp [e]
      linarith only [first_fac hr m hH₀ ha hr₁ hr₂, first_fac hs m hH₀ ha hs₁ hs₂,
        second_fac ht m hH₀ ha ht₂, second_fac hu m hH₀ ha hu₂, div_pos hm₀ hH₀]
    rcases le_total (m : ℝ) (H^4) with hnear | hfar
    · exact short_fac (by linarith only [hH]) hm₀ he he' (hf.near m hMm hmn hnear)
        hcost (hv.near m hm hmn hnear) (hv.nonneg _)
    · exact long_fac hH₀ hm₀ he' (hf.far m hfar hmn) hcost (hv.far m hfar hmn)
  have blkNeg (k d : ℕ) (hkd : Span n k d) (hd : j ≤ d) :
      form F V a e r s t u (block k d) < 0 := by
    have hfee := charge_block ha hB (show e = a/r + a/s by rfl) he' hr hs ht hu hj hb hkd hd
    have hd₀ : 0 ≤ (d : ℝ) / (10 * H) := by positivity
    have hv' : (d : ℝ) - 4*M ≤ V (block k d) := by linarith only [hd₀, hv.bound k d hkd]
    have htail := mul_le_mul_of_nonneg_left hv' hcoef
    unfold form
    linarith only [ha, hM, hB, hfee, htail, hf.bound k d hkd, mul_nonneg he (Nat.cast_nonneg M)]
  refine ⟨form F V a e r s t u, form_add hf.add hv.add a e r s t u, ?_, facPos, ?_, blkNeg⟩
  · intro m hm hmn
    rcases lt_or_ge m M with hsmall | hlarge
    · have vanish {p : ℕ} (hp : p.Prime) (hp' : 10^7 * a ≤ p) : v p m.factorial = 0 := by
        apply v_fac_zero hp (hsmall.trans_le _)
        exact Nat.cast_le (α := ℝ) |>.mp (by linarith only [hp', hM, ha])
      simpa [form, charge, vanish hr hr₁, vanish hs hs₁, vanish ht ht₁, vanish hu hu₁,
        hv.low m hsmall] using hf.base m hm hmn
    · exact (facPos m hm hmn hlarge).le
  · intro k d hkd
    rcases lt_or_ge d j with hsmall | hlarge
    · have hfee : 0 ≤ charge a r s t u (block k d) :=
        add_nonneg (mul_nonneg ha.le (add_nonneg (v_nonneg _ _) (v_nonneg _ _)))
          (mul_nonneg (by positivity) (add_nonneg (v_nonneg _ _) (v_nonneg _ _)))
      unfold form
      linarith only [hf.start k d hkd hsmall, hfee, mul_nonneg hcoef (hv.nonneg (block k d))]
    · exact (blkNeg k d hkd hlarge).le


end Separated
