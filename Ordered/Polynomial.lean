module

public import Ordered.Mass
public import Ordered.Maximum

@[expose] public section

/-! # Polynomial control of the unmatched factorials

The statement pairs the shorter side with the largest arguments on the
longer side, in any order that preserves the pointwise gap. -/

noncomputable section
open Real Finset
namespace Ordered

/-- Separating the two terms preserves linear dependence on T. -/
theorem invert_mass {T s S b : ℝ} (ht : 1 ≤ T) (hs : 1 ≤ s) (hb : 1 ≤ b)
    (h : S ≤ 40 * s * (T + 2000 * exp 2 * (max T S)^exponent b)) :
    S ≤ max (80 * s * T) ((160000 * exp 2 * s)^(2*b)) := by
  by_cases small : S ≤ 80 * s * T
  · exact le_max_of_le_left small
  have ht0 : 0 < T := by linarith
  have big : T < S := lt_of_le_of_lt
    (by nlinarith only [ht0, hs] : T ≤ 80 * s * T) (lt_of_not_ge small)
  have spos := ht0.trans big
  rw [max_eq_right big.le] at h
  have hb0 : 0 < 2*b := by linarith
  have estimate : S ≤ (160000 * exp 2 * s) * S^exponent b := by
    linarith only [h, lt_of_not_ge small]
  have he : S^(1/(2*b)) ≤ 160000 * exp 2 * s := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos spos (exponent b))
    rw [← Real.rpow_add spos, show 1/(2*b)+exponent b = 1 by unfold exponent; ring, Real.rpow_one]
    exact estimate
  have lifted := Real.rpow_le_rpow (Real.rpow_nonneg spos.le _) he hb0.le
  rw [← Real.rpow_mul spos.le, one_div, inv_mul_cancel₀ hb0.ne', Real.rpow_one] at lifted
  exact le_max_of_le_right lifted

def BoundAt (e C : ℝ) : Prop :=
  ∀ (xs : List (ℕ × ℕ)) (us : List ℕ),
    xs ≠ [] →
    (∀ x ∈ xs, x.2 + 2 ≤ x.1) →
    (∀ x ∈ xs, 2 ≤ x.2) →
    (∀ x ∈ xs, ∀ u ∈ us, u ≤ x.2) →
    (∀ u ∈ us, 2 ≤ u) →
    (xs.map fun x => x.1.factorial).prod =
      (xs.map fun x => x.2.factorial).prod * (us.map Nat.factorial).prod →
    (us.sum:ℝ) ≤ C * (xs.length:ℝ)^e ∧
    ∀ x ∈ xs, log x.1 ≤ C * (xs.length:ℝ)^e

theorem bound_from_pair {b K : ℝ} (hb : 1 ≤ b) (hb' : b ≤ 2)
    (hK : 0 ≤ K) (inp : PairInput b K) :
    ∃ C : ℝ, 0 < C ∧ BoundAt (2*b) C := by
  let T := ⌈exp (1024+K)⌉₊
  have ht : exp (1024+K) ≤ (T:ℝ) := Nat.le_ceil _
  have ht1 : 1 ≤ (T:ℝ) := by linarith [Real.add_one_le_exp (1024+K)]
  have large : 1024+K ≤ log T :=
    (Real.le_log_iff_exp_le (by linarith : (0:ℝ) < T)).mpr ht
  let B := max (80*(T:ℝ)) ((160000 * exp 2)^(2*b))
  have hp : 0 < B := by unfold B; positivity
  refine ⟨K+8*B, by positivity, ?_⟩
  intro xs us hx hgap hlow hcut hus heq
  have hs : 1 ≤ (xs.length:ℝ) := by
    exact_mod_cast (show 1 ≤ xs.length from List.length_pos_of_ne_nil hx)
  have h := mass_bound hb hb' hK inp (T := T) (by linarith) (by linarith)
    xs us hgap hlow hcut hus heq
  have hsum : (us.sum:ℝ) ≤ B*(xs.length:ℝ)^(2*b) := by
    refine (invert_mass ht1 hs hb h).trans (max_le ?_ ?_)
    · have hs' : (xs.length:ℝ) ≤ (xs.length:ℝ)^(2*b) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hs (show (1:ℝ) ≤ 2*b by linarith)
      rw [mul_right_comm]
      exact mul_le_mul (le_max_left _ _) hs' (by positivity) (le_trans (by positivity) (le_max_left _ _))
    · rw [Real.mul_rpow (by positivity : 0 ≤ 160000 * exp 2) (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have sp : 1 ≤ (xs.length:ℝ)^(2*b) := Real.one_le_rpow hs (by linarith)
  have cost := le_mul_of_one_le_right hK sp
  constructor
  · exact hsum.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  intro x mx
  have hm := log_upper hb hb' inp xs us hgap (equality_blocks xs us hgap heq) x mx
  linarith only [hm, cost, hsum]

theorem raise_bound {e f C : ℝ} (h : BoundAt e C) (hc : 0 ≤ C) (hef : e ≤ f) :
    BoundAt f C := by
  intro xs us hx hgap hlow hcut hus heq
  have hs : 1 ≤ (xs.length:ℝ) := by
    exact_mod_cast (show 1 ≤ xs.length from List.length_pos_of_ne_nil hx)
  obtain ⟨h₁,h₂⟩ := h xs us hx hgap hlow hcut hus heq
  have u := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hs hef) hc
  exact ⟨h₁.trans u, fun x hmem => (h₂ x hmem).trans u⟩

end Ordered
