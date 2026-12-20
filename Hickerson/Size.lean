module

public import Hickerson.Residues
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
An elementary cutoff for the residual block. The bounds use the binary
valuations of factorials, a tangent-line estimate and Bertrand's postulate.
-/

namespace Hickerson
namespace SizeBounds
open Finset

private noncomputable def lg (x : ℝ) : ℝ := Real.log x / Real.log 2
private lemma lpos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma lg_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    lg (x * y) = lg x + lg y := by
  simp only [lg, Real.log_mul hx.ne' hy.ne', add_div]

private lemma lg_pow (x : ℝ) (a : ℕ) : lg (x ^ a) = a * lg x := by
  rw [lg, Real.log_pow, mul_div_assoc, lg]

private lemma lg_two_pow (a : ℕ) : lg (2 ^ a) = a := by
  rw [lg_pow, lg, div_self lpos.ne', mul_one]

private lemma lg_lt_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    lg x < lg y ↔ x < y :=
  (div_lt_div_iff_of_pos_right lpos).trans (Real.log_lt_log_iff hx hy)

private lemma lg_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : lg x ≤ lg y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy) lpos.le

private lemma lg_bounds {x : ℕ} (hx : 0 < x) :
    (x.log2 : ℝ) ≤ lg x ∧ lg x < x.log2 + (1 : ℝ) := by
  rw [Nat.log2_eq_log_two]
  have lo : (2 : ℝ) ^ Nat.log 2 x ≤ x := by
    exact_mod_cast Nat.pow_log_le_self 2 hx.ne'
  have hi : (x : ℝ) < 2 ^ (Nat.log 2 x + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
  have h₁ := lg_mono (by positivity) lo
  have h₂ := (lg_lt_iff (by positivity) (by positivity)).mpr hi
  rw [lg_two_pow] at h₁ h₂
  push_cast at h₂
  exact ⟨h₁, h₂⟩

private lemma lg_pow_nat_le {x a : ℕ} (h : 2 ^ a ≤ x) : (a : ℝ) ≤ lg x := by
  rw [← lg_two_pow a]
  exact lg_mono (by positivity) (by exact_mod_cast h)

private lemma digitSum {a : ℕ} (ha : 0 < a) :
    ((2 : ℕ).digits a).sum ≤ a.log2 + 1 := by
  have aux (s : List ℕ) (hs : ∀ x ∈ s, x < 2) : s.sum ≤ s.length := by
    induction s with
    | nil => simp
    | cons x xs ih =>
      rw [List.sum_cons, List.length_cons]
      have hx := hs x (by simp)
      have hxs := ih (fun y hy => hs y (List.mem_cons_of_mem x hy))
      omega
  rw [Nat.log2_eq_log_two, ← Nat.length_digits 2 a (by decide) ha.ne']
  exact aux _ (fun _ h => Nat.digits_lt_base (by decide) h)

private lemma fval (a : ℕ) :
    a.factorial.factorization 2 = a - ((2 : ℕ).digits a).sum := by
  simpa using Nat.sub_one_mul_factorization_factorial (n := a) Nat.prime_two

private lemma fval_bounds {a : ℕ} (ha : 0 < a) :
    a ≤ a.factorial.factorization 2 + (a.log2 + 1) := by
  rw [fval]
  have := digitSum ha
  omega

private lemma fac_cast (a : ℕ) : 0 < (a.factorial : ℝ) := by
  exact_mod_cast a.factorial_pos

private lemma lower_fac {a : ℕ} (ha : 0 < a) :
    (a : ℝ) * (lg a - 3 / 2) < lg a.factorial := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hf := fac_cast a
  have h := Real.log_le_log (by positivity)
    (Real.pow_div_factorial_le_exp a ha'.le a)
  rw [Real.log_div (by positivity) hf.ne', Real.log_pow, Real.log_exp] at h
  have hh : 1 < 3 / 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
  unfold lg
  have := lpos
  field_simp
  linarith only [h, mul_lt_mul_of_pos_left hh ha']

private lemma line_sum (a : ℕ) :
    (∑ i ∈ range a, 2 * ((i : ℝ) + 1)) = (a : ℝ) * (a + 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

private lemma upper_fac {a : ℕ} (ha : 0 < a) :
    lg a.factorial ≤ (a : ℝ) * (lg a - 1) + 3 / 2 := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hp (i : ℕ) : Real.log ((i : ℝ) + 1) ≤
      Real.log a - Real.log 2 + 2 * ((i : ℝ) + 1) / a - 1 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 2 * ((i : ℝ) + 1) / a by positivity)
    rw [Real.log_div (by positivity) ha'.ne', Real.log_mul (by norm_num) (by positivity)] at h
    linarith only [h]
  have hs := Finset.sum_le_sum (s := range a) (fun i _ => hp i)
  rw [sum_sub_distrib, sum_add_distrib, ← sum_div, line_sum, sum_const,
    sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul,
    mul_div_cancel_left₀ _ ha'.ne'] at hs
  have eq : Real.log (a.factorial : ℝ) = ∑ i ∈ range a, Real.log ((i : ℝ) + 1) := by
    rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod, Real.log_prod]
    · simp
    · intros
      positivity
  rw [← eq] at hs
  unfold lg
  have := lpos
  field_simp
  linarith [Real.log_two_gt_d9]

private lemma slack (k : ℕ) (hk : 7 ≤ k) :
    ((k : ℝ) + 1) * (k + 1/2) + 3/2 ≤ 2 ^ k / 2 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk' : 7 ≤ (k : ℝ) := by exact_mod_cast hk
    rw [pow_succ]
    push_cast
    nlinarith

private lemma small_numeric :
    ∀ a : Fin 128, 3 ≤ a.val → a.val.factorial ≤ 2 ^ (6 * (a.val - (a.val.log2 + 1))) := by
  decide +kernel

private lemma small_fac {a : ℕ} (ha : 2 ≤ a) (h : a < 128) :
    lg a.factorial ≤ 6 * (a.factorial.factorization 2 : ℝ) := by
  have low := fval_bounds (show 0 < a by omega)
  have hp : a.factorial ≤ 2 ^ (6 * a.factorial.factorization 2) := by
    by_cases h2 : a = 2
    · subst a
      rw [fval]
      decide +kernel
    · apply (small_numeric ⟨a,h⟩ (by dsimp; omega)).trans
      apply Nat.pow_le_pow_right (by decide)
      dsimp
      omega
  have hl := lg_mono (fac_cast a)
    (show (a.factorial : ℝ) ≤ 2 ^ (6 * a.factorial.factorization 2) by exact_mod_cast hp)
  rw [lg_two_pow] at hl
  exact_mod_cast hl

private lemma big_fac {a : ℕ} (ha : 128 ≤ a) :
    lg a.factorial ≤ (lg a - 1/2) * (a.factorial.factorization 2 : ℝ) := by
  have ha0 : 0 < a := by omega
  have hk : 7 ≤ a.log2 := by
    rw [Nat.log2_eq_log_two]
    exact Nat.le_log_of_pow_le (by decide) ha
  obtain ⟨hlo,hhi⟩ := lg_bounds ha0
  have hp : (2 : ℝ) ^ a.log2 ≤ a := by
    rw [Nat.log2_eq_log_two]
    exact_mod_cast Nat.pow_log_le_self 2 ha0.ne'
  have hm : (a : ℝ) ≤ (a.factorial.factorization 2 : ℝ) + (a.log2 + (1 : ℝ)) :=
    by exact_mod_cast fval_bounds ha0
  have h7 : 7 ≤ (a.log2 : ℝ) := by exact_mod_cast hk
  apply (upper_fac ha0).trans
  have hh := mul_le_mul_of_nonneg_left hm (show 0 ≤ lg a - 1/2 by linarith)
  have he := mul_le_mul_of_nonneg_right hhi.le (show 0 ≤ (a.log2 : ℝ)+1 by positivity)
  nlinarith only [hh, he, slack _ hk, hp]

private lemma list_log (l : List ℕ) (c : ℝ)
    (h : ∀ a ∈ l, lg a.factorial ≤ c * (a.factorial.factorization 2 : ℝ)) :
    lg (l.map Nat.factorial).prod ≤ c * ((l.map Nat.factorial).prod.factorization 2 : ℝ) := by
  induction l with
  | nil => simp [lg]
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hp : (l.map Nat.factorial).prod ≠ 0 := by
      simp [List.prod_eq_zero_iff, List.mem_map, Nat.factorial_ne_zero]
    rw [List.map_cons, List.prod_cons, Nat.factorization_mul a.factorial_ne_zero hp,
        Finsupp.add_apply, Nat.cast_add, Nat.cast_mul, lg_mul (fac_cast a) (by positivity)]
    rw [mul_add]
    exact add_le_add ha hl

variable {n d m : ℕ} {l : List ℕ}

private lemma block_log (h : Case n d m l) (c : ℝ) (hc : 0 ≤ c)
    (hc' : ∀ a ∈ l, lg a.factorial ≤ c * (a.factorial.factorization 2 : ℝ)) :
    lg (block n d) ≤ c * (lg n + d) := by
  have e := list_log l c hc'
  rw [h.prod] at e
  apply e.trans
  refine mul_le_mul_of_nonneg_left ?_ hc
  have hd : 0 < d := lt_of_lt_of_le (by decide) h.hd
  have hn : d ≤ n := (Nat.le_add_left _ _).trans h.hnm
  obtain ⟨r, hr, hv⟩ := block_factorization_bound hd hn Nat.prime_two
  have hrn : 2 ^ (n-r).factorization 2 ≤ n :=
    (Nat.le_of_dvd (by omega : 0 < n-r) (Nat.ordProj_dvd (n-r) 2)).trans (Nat.sub_le n r)
  have hv' : (block n d).factorization 2 ≤ (n-r).factorization 2 + d := by
    rw [fval] at hv
    omega
  apply le_trans (b := (((n-r).factorization 2 + d : ℕ) : ℝ)) (by exact_mod_cast hv')
  rw [Nat.cast_add]
  exact add_le_add_left (lg_pow_nat_le hrn) _

private lemma block_half (h : Case n d m l) :
    ∀ i ∈ range d, n < 2*(n-i) := by
  have hd := h.hd
  have hnm := h.hnm
  have hm := h.hm
  obtain ⟨p,hp,hpn,hnp⟩ := Nat.exists_prime_lt_and_le_two_mul (n/2) (by omega)
  intro i hi
  have hi' := mem_range.mp hi
  by_contra! e
  have hpd : p ∣ block n d := by
    have t := dvd_prod_of_mem (fun j => n-j) (mem_range.mpr (show n-p < d by omega))
    rwa [Nat.sub_sub_self (by omega : p ≤ n)] at t
  have := h.le_of_prime_dvd hp hpd
  omega

private lemma block_lower (h : Case n d m l) :
    (d : ℝ) * (lg n - 1) ≤ lg (block n d) ∧
    (d : ℝ) * lg m ≤ lg (block n d) := by
  have hm : 0 < m := lt_of_lt_of_le (by decide) h.hm
  have hnm := h.hnm
  have hn : 0 < n := by omega
  have aux {x : ℝ} (hx : 0 < x) (t : ∀ i ∈ range d, x ≤ ((n-i : ℕ) : ℝ)) :
      (d : ℝ) * lg x ≤ lg (block n d) := by
    rw [← lg_pow, block, Nat.cast_prod]
    apply lg_mono (by positivity)
    simpa using Finset.prod_le_prod₀ (s := range d) (f := fun _ => x) (fun _ _ => hx.le) t
  constructor
  · have eq : lg ((n : ℝ)/2) = lg n - 1 := by
      rw [lg, Real.log_div (by positivity) (by norm_num), sub_div, lg, div_self lpos.ne']
    rw [← eq]
    refine aux (by positivity) fun i hi => ?_
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    rw [mul_comm]
    exact_mod_cast (block_half h i hi).le
  · refine aux (by positivity) fun i hi => ?_
    have := mem_range.mp hi
    exact_mod_cast (show m ≤ n-i by omega)

private lemma block_upper (h : Case n d m l) :
    (m : ℝ) * (lg m - 3/2) < (d : ℝ) * lg n := by
  have hm : 0 < m := lt_of_lt_of_le (by decide) h.hm
  have hn : d ≤ n := (Nat.le_add_left _ _).trans h.hnm
  have hp : 0 < block n d := Finset.prod_pos fun i hi =>
    Nat.sub_pos_of_lt ((mem_range.mp hi).trans_le hn)
  have hb : block n d ≤ n ^ d := by
    simpa [block] using Finset.prod_le_prod₀ (s := range d) (fun i _ => Nat.zero_le (n-i))
      (fun i _ => Nat.sub_le n i)
  rw [← lg_pow]
  exact (lower_fac hm).trans_le (lg_mono (fac_cast _)
    (by exact_mod_cast (Nat.le_of_dvd hp (h.lowDvd (le_refl m))).trans hb))

private lemma large_b (hm : 10 ≤ lg m) (hm' : 0 < m) : (lg m)^3 ≤ (m : ℝ) := by
  have hpos : 0 < (m : ℝ) := by exact_mod_cast hm'
  have hx : (lg m / 10 : ℝ) ≤ Real.exp ((Real.log m - 10 * Real.log 2)/3) := by
    apply le_trans _ (Real.add_one_le_exp _)
    have eq : lg m * Real.log 2 = Real.log m := div_mul_cancel₀ _ lpos.ne'
    nlinarith [mul_nonneg (sub_nonneg.mpr hm)
      (sub_nonneg.mpr (show 3/10 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]))]
  have hy := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ lg m / 10) hx 3
  rw [← Real.exp_nat_mul] at hy
  norm_num only [Nat.cast_ofNat] at hy
  rw [show (3:ℝ) * ((Real.log m - 10 * Real.log 2)/3) =
      Real.log m - (↑(10:ℕ) : ℝ) * Real.log 2 by push_cast; ring,
      Real.exp_sub, Real.exp_log hpos, Real.exp_nat_mul, Real.exp_log (by norm_num)] at hy
  linarith

private lemma seven_b (hm : 7 ≤ lg m) (hm' : 0 < m) : 
    128 * (lg m)^2 ≤ 49 * (m : ℝ) := by
  have hpos : 0 < (m : ℝ) := by exact_mod_cast hm'
  have hx : (lg m / 7 : ℝ) ≤ Real.exp ((Real.log m - 7 * Real.log 2)/2) := by
    apply le_trans _ (Real.add_one_le_exp _)
    have eq : lg m * Real.log 2 = Real.log m := div_mul_cancel₀ _ lpos.ne'
    nlinarith [mul_nonneg (sub_nonneg.mpr hm)
      (sub_nonneg.mpr (show 2/7 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]))]
  have hy := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ lg m / 7) hx 2
  rw [← Real.exp_nat_mul] at hy
  norm_num only [Nat.cast_ofNat] at hy
  rw [show (2:ℝ) * ((Real.log m - 7 * Real.log 2)/2) =
      Real.log m - (↑(7:ℕ) : ℝ) * Real.log 2 by push_cast; ring,
      Real.exp_sub, Real.exp_log hpos, Real.exp_nat_mul, Real.exp_log (by norm_num)] at hy
  linarith
private lemma numeric (b H D M : ℝ) (hb : 7 ≤ b) (hh : 12 ≤ H)
    (hl : D * (H - 1) ≤ (b - 1/2) * (H + D))
    (hm : D * b ≤ (b - 1/2) * (H + D)) (ho : M * (b - 3/2) < D * H)
    (hbig : 10 ≤ b → b^3 ≤ M) (hmid : 8 ≤ b → 256 ≤ M)
    (hseven : 128 * b^2 ≤ 49 * M) : 41 ≤ H ∧ D < b + 1 := by
  have hp : 0 ≤ H := by linarith
  have bp : 0 ≤ b := by linarith
  have mp : 128 ≤ M := by nlinarith [sq_nonneg (b-7)]
  have hdb : D < 2*b := by
    by_contra! hd
    have hh' : H ≤ 2*b := by
      by_contra! h'
      have := mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ H-b-1/2 by linarith)
      nlinarith [mul_nonneg (sub_nonneg.mpr h'.le) (show 0 ≤ b by linarith)]
    by_cases h10 : 10 ≤ b
    · have hx := mul_le_mul_of_nonneg_right (show D ≤ 2*b*H by linarith) hp
      have hy := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hh' 2) bp
      have hz := mul_nonneg (show 0 ≤ M by linarith) (show 0 ≤ b-19/2 by linarith)
      linarith only [hx,hy,hz,ho,hbig h10]
    by_cases h8 : 8 ≤ b
    · have ht : D ≤ 76 := by
        have := mul_nonneg (show 0 ≤ 10-b by linarith) (show 0 ≤ H+D by linarith)
        by_contra! hD
        nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hD.le)]
      have hu := mul_le_mul_of_nonneg_right ht hp
      nlinarith [mul_nonneg (sub_nonneg.mpr h8) (show 0 ≤ M by linarith), hmid h8]
    · have ht : D ≤ 26 := by
        have := mul_nonneg (show 0 ≤ 8-b by linarith) (show 0 ≤ H+D by linarith)
        by_contra! hD
        nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hD.le)]
      have hu := mul_le_mul_of_nonneg_right ht hp
      nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ M by linarith)]
  have hmh : M < 3*H := by
    by_contra! h
    have := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ b - 3/2 by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hdb.le hp,
      mul_nonneg (show 0 ≤ b - 9/2 by linarith) hp]
  refine ⟨by linarith, ?_⟩
  by_contra! hd
  have hh' : b + 1/2 ≤ H := by nlinarith [sq_nonneg (b-7)]
  have ht := mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hh')
  nlinarith [sq_nonneg (b-7)]

private lemma large_case (h : Case n d m l) (hn : 2^12 ≤ n) (hm : 128 ≤ m) :
    2^41 ≤ n ∧ d ≤ Nat.log2 m + 1 := by
  have hb : 7 ≤ lg m := by exact_mod_cast lg_pow_nat_le (x := m) (a := 7) hm
  have hh : 12 ≤ lg n := by exact_mod_cast lg_pow_nat_le hn
  have hm' : 0 < m := by omega
  have hc := block_log h (lg m - 1/2) (by linarith) (by
    intro a ha
    obtain ⟨hlo,hhi⟩ := h.bounds a ha
    by_cases hsmall : a < 128
    · exact (small_fac hlo hsmall).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · have hg := lg_mono (by exact_mod_cast (show 0 < a by omega))
        (show (a : ℝ) ≤ m by exact_mod_cast hhi)
      exact (big_fac (by omega)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  have h8 : 8 ≤ lg m → (256:ℝ) ≤ m := by
    intro h8
    by_contra! t
    have ht := (lg_lt_iff (by positivity) (by positivity)).mpr
      (show (m:ℝ) < 2^8 by norm_num; exact_mod_cast t)
    rw [lg_two_pow] at ht
    norm_num at ht
    linarith
  obtain ⟨hn41,hd⟩ := numeric _ _ _ _ hb hh ((block_lower h).1.trans hc)
    ((block_lower h).2.trans hc) (block_upper h) (fun t => large_b t hm')
    h8 (seven_b hb hm')
  constructor
  · by_contra! ht
    have hp : 0 < n := by omega
    have ht' := (lg_lt_iff (by positivity) (by positivity)).mpr
      (show (n:ℝ) < 2^41 by exact_mod_cast ht)
    rw [lg_two_pow] at ht'
    norm_num at ht'
    linarith
  · have ht : (d:ℝ) < (m.log2:ℝ) + 1 + 1 := by linarith [(lg_bounds hm').2]
    have hd' : d < m.log2 + 1 + 1 := by exact_mod_cast ht
    omega

private lemma small_case (h : Case n d m l) (hm : m < 128) :
    (d : ℝ) * (lg n - 1) ≤ 6 * (lg n + d) :=
  (block_lower h).1.trans (block_log h 6 (by norm_num) (fun a ha =>
    small_fac (h.bounds a ha).1 ((h.bounds a ha).2.trans_lt hm)))

end SizeBounds

open SizeBounds

theorem Case.size {n d m : ℕ} {l : List ℕ} (h : Case n d m l) (hn : 2^20 ≤ n) :
    (m < 128 → d ≤ 9) ∧ (128 ≤ m → 2^41 ≤ n ∧ d ≤ Nat.log2 m + 1) := by
  refine ⟨fun hm => ?_, large_case h (by omega)⟩
  have hh : 20 ≤ lg n := by exact_mod_cast lg_pow_nat_le hn
  by_contra! hd
  have hd' : 10 ≤ (d : ℝ) := by exact_mod_cast (show 10 ≤ d by omega)
  nlinarith [small_case h hm, mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hd')]

theorem Case.tiny_size {n d m : ℕ} {l : List ℕ} (h : Case n d m l)
    (hn : 2^12 ≤ n) (hn' : n < 2^20) : d ≤ 14 ∧ m < 32 := by
  have hm : m < 128 := by
    by_contra! hm
    have := (large_case h hn hm).1
    omega
  have hh : 12 ≤ lg n := by exact_mod_cast lg_pow_nat_le hn
  have hd : d ≤ 14 := by
    by_contra! hd
    have hd' : 15 ≤ (d : ℝ) := by exact_mod_cast (show 15 ≤ d by omega)
    nlinarith [small_case h hm, mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hd')]
  refine ⟨hd, ?_⟩
  by_contra! hm'
  obtain ⟨r, -, hr, hdiv⟩ := h.residue_le hm' hd 2 20 11 Nat.prime_two
    (by decide +kernel) (by decide +kernel)
  have := Nat.le_of_dvd (by omega : 0 < n - r) hdiv
  omega

private lemma fac31 {a : ℕ} (ha : 2 ≤ a) (h : a < 32) :
    lg a.factorial ≤ (9/2) * (a.factorial.factorization 2 : ℝ) := by
  have cert : ∀ i : Fin 32, 2 ≤ i.val →
      i.val.factorial ^ 2 ≤ 2 ^ (9 * (i.val - ((2:ℕ).digits i.val).sum)) := by
    decide +kernel
  have hp : a.factorial ^ 2 ≤ 2 ^ (9 * a.factorial.factorization 2) := by
    rw [fval]
    exact cert ⟨a,h⟩ ha
  have hf := fac_cast a
  have hl := lg_mono (by positivity)
    (show (a.factorial : ℝ)^2 ≤ 2 ^ (9 * a.factorial.factorization 2) by exact_mod_cast hp)
  rw [lg_two_pow, lg_pow] at hl
  push_cast at hl
  linarith

def tinyPower (d j : ℕ) : ℕ := (2 * d * (j - 1) + 8) / 9 - (d - 2)

theorem Case.tiny_residue {n d m j : ℕ} {l : List ℕ} (h : Case n d m l)
    (hd : d ≤ 14) (hm : m < 32) (hj : 1 ≤ j) (hn : 2^j ≤ n) :
    ∃ r < d, 2^(tinyPower d j) ∣ n-r := by
  have hd0 := h.hd
  have hdn : d ≤ n := (Nat.le_add_left _ _).trans h.hnm
  have hg := list_log l (9/2) (fun a ha => fac31 (h.bounds a ha).1
    ((h.bounds a ha).2.trans_lt hm))
  rw [h.prod] at hg
  have hv : 2*d*(j-1) ≤ 9 * (block n d).factorization 2 := by
    have hh := mul_le_mul_of_nonneg_left (lg_pow_nat_le hn) (Nat.cast_nonneg (α:=ℝ) d)
    have hx : 2*(d:ℝ)*((j-1:ℕ):ℝ) ≤ 9 * ((block n d).factorization 2 : ℝ) := by
      rw [Nat.cast_sub hj, Nat.cast_one]
      linarith only [hh, hg, (block_lower h).1]
    exact_mod_cast hx
  have ht : (d-1).factorial.factorization 2 ≤ d-2 := by
    rw [fval]
    have cert : ∀ i : Fin 15, 2 ≤ i.val →
        i.val - 1 - ((2:ℕ).digits (i.val - 1)).sum ≤ i.val - 2 := by decide +kernel
    exact cert ⟨d, by omega⟩ hd0
  obtain ⟨r,hr,hrv⟩ := block_factorization_bound (by omega : 0 < d) hdn Nat.prime_two
  refine ⟨r,hr,(Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr ?_⟩
  unfold tinyPower
  omega

end Hickerson
