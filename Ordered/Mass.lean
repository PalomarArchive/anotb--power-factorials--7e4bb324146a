module

public import Ordered.Caps
public import Ordered.Blocks
public import Ordered.Products

@[expose] public section

/-! # A bound for all matched lists with one common residual cutoff -/

noncomputable section
open Real Finset Power373 Power373.TailLog
namespace Ordered

/-- If the arithmetic threshold is larger than all unmatched arguments,
a matched factorial may start below the threshold. The exponential
series bounds its charge without any restriction on its length. -/
theorem short_start {R P a k : ℕ} {b : ℝ} (h : Scale R P b)
    (ha : 2 ≤ a) (haR : a ≤ R) : charge R P (block a k) ≤ R := by
  have hc := h.factorial_cap (a+k)
  rw [← block_fact, charge_mul _ _ (Nat.factorial_pos _) (block_pos _ _)] at hc
  have hlow := h.factorial_cost ha haR
  linarith [Nat.cast_nonneg (α := ℝ) a]

/-- The largest unmatched argument, raised to T if necessary. -/
def level (T : ℕ) (us : List ℕ) : ℕ := max T (us.toFinset.sup id)

private theorem level_small (T : ℕ) (us : List ℕ) :
    level T us ≤ max T us.sum := by
  refine max_le_max_left _ (Finset.sup_le fun u hu => ?_)
  change u ≤ us.sum
  have h := List.mem_toFinset.mp hu
  obtain ⟨l,r,he⟩ := List.append_of_mem h
  rw [he,List.sum_append,List.sum_cons]
  omega

private theorem level_spec (T : ℕ) (us : List ℕ) {u : ℕ} (hu : u ∈ us) :
    u ≤ level T us :=
  le_trans (Finset.le_sup (f := id) (List.mem_toFinset.mpr hu)) (le_max_right _ _)

private theorem level_alt {T a : ℕ} {us : List ℕ}
    (ha : ∀ u ∈ us, u ≤ a) (hlt : a < level T us) : level T us = T := by
  have le : us.toFinset.sup id ≤ a :=
    Finset.sup_le fun u hu => ha _ (List.mem_toFinset.mp hu)
  unfold level at *
  exact max_eq_left (by omega)

/-- No sorting is needed. Every unmatched right argument must be at
most every matched right argument. The two main lists may interlace. -/
theorem mass_bound {b K : ℝ} (hb : 1 ≤ b) (hb' : b ≤ 2)
    (hK : 0 ≤ K) (inp : PairInput b K)
    {T : ℕ} (ht : 1024 ≤ log T) (htK : K ≤ log T)
    (xs : List (ℕ × ℕ)) (us : List ℕ)
    (hgap : ∀ x ∈ xs, x.2 + 2 ≤ x.1)
    (hlow : ∀ x ∈ xs, 2 ≤ x.2)
    (hcut : ∀ x ∈ xs, ∀ u ∈ us, u ≤ x.2)
    (hus : ∀ u ∈ us, 2 ≤ u)
    (heq : (xs.map fun x => x.1.factorial).prod =
      (xs.map fun x => x.2.factorial).prod * (us.map Nat.factorial).prod) :
    (us.sum:ℝ) ≤ 40 * xs.length *
      (T + 2000 * exp 2 * (max (T:ℝ) us.sum)^exponent b) := by
  let R := level T us
  have ht0 : 0 < (T:ℝ) := Nat.cast_pos.mpr
    (Nat.pos_of_ne_zero fun e => by norm_num [e] at ht)
  have htr : (T:ℝ) ≤ R := by exact_mod_cast (le_max_left T (us.toFinset.sup id))
  have hle := Real.log_le_log ht0 htr
  obtain ⟨P,hP⟩ := choose_scale hb hb' (ht.trans hle)
  have hr : (R:ℝ) ≤ max (T:ℝ) us.sum := by
    exact_mod_cast level_small T us
  have hpos := lt_of_lt_of_le ht0 htr
  have hα : 0 ≤ exponent b := le_trans (by norm_num) (exponent_range hb hb').1
  have hsize := Real.rpow_le_rpow hpos.le hr hα
  have hu (u : ℕ) (hu : u ∈ us) : (u:ℝ)/40 ≤ charge R P u.factorial :=
    hP.factorial_cost (hus u hu) (level_spec T us hu)
  refine sum_bound xs us hgap heq hu ?_
  intro x hx
  have ha := hlow x hx
  have hk : 2 ≤ x.1-x.2 := by have := hgap x hx; omega
  by_cases hs : R ≤ x.2
  · refine (block_charge hP hK (htK.trans hle) inp hs hk).trans ?_
    have hbound := hP.size.trans (mul_le_mul_of_nonneg_left hsize (by positivity))
    linarith only [hbound,ht0]
  · have hrT : R = T := level_alt (hcut x hx) (lt_of_not_ge hs)
    refine (short_start hP ha (le_of_not_ge hs)).trans ?_
    rw [hrT]
    exact le_add_of_nonneg_right (by positivity)

end Ordered
