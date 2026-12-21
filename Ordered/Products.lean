module

public import Ordered.Base

@[expose] public section

/-! # Cancelling paired factorials and summing the interval bounds

Each pair (n,a) contributes the interval product over (a,n].
The lists can have repeated arguments. -/

noncomputable section
open Real Finset Power373 Power373.TailLog
namespace Ordered

theorem charge_mul (R P : ℕ) {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    charge R P (x*y) = charge R P x + charge R P y := by
  have hp : paid (P+1) (x*y) = paid (P+1) x + paid (P+1) y := by
    unfold paid
    simp only [v_add _ x y hx.ne' hy.ne', add_mul, sum_add_distrib]
  unfold charge
  rw [hp, Nat.cast_mul, Real.log_mul (Nat.cast_pos.mpr hx).ne' (Nat.cast_pos.mpr hy).ne']
  ring

private theorem map_prod_pos {α : Type*} (xs : List α) (f : α → ℕ)
    (hf : ∀ x, 0 < f x) : 0 < (xs.map f).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons]
    exact Nat.mul_pos (hf x) ih

private theorem paired_factorials (xs : List (ℕ × ℕ))
    (hgap : ∀ x ∈ xs, x.2 + 2 ≤ x.1) :
    (xs.map fun x => x.1.factorial).prod =
      (xs.map fun x => x.2.factorial).prod *
        (xs.map fun x => block x.2 (x.1-x.2)).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hg := hgap x List.mem_cons_self
    have hb := block_fact x.2 (x.1-x.2)
    rw [Nat.add_sub_of_le (by omega : x.2 ≤ x.1)] at hb
    specialize ih fun y hy => hgap y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, List.prod_cons, ← hb, ih]
    ac_rfl

/-- Cancel all matched right factorials, leaving the residual product. -/
theorem equality_blocks (xs : List (ℕ × ℕ)) (us : List ℕ)
    (hgap : ∀ x ∈ xs, x.2 + 2 ≤ x.1)
    (heq : (xs.map fun x => x.1.factorial).prod =
      (xs.map fun x => x.2.factorial).prod * (us.map Nat.factorial).prod) :
    (xs.map fun x => block x.2 (x.1-x.2)).prod = (us.map Nat.factorial).prod := by
  rw [paired_factorials xs hgap] at heq
  exact Nat.eq_of_mul_eq_mul_left
    (map_prod_pos xs (fun x => x.2.factorial) (fun _ => Nat.factorial_pos _)) heq

private theorem residual_sum {R P : ℕ} (us : List ℕ)
    (lo : ∀ u ∈ us, (u : ℝ)/40 ≤ charge R P u.factorial) :
    (us.sum : ℝ)/40 ≤ charge R P (us.map Nat.factorial).prod := by
  induction us with
  | nil => simp [charge, paid, v]
  | cons u us ih =>
    rw [List.sum_cons, Nat.cast_add, add_div, List.map_cons, List.prod_cons,
      charge_mul R P (Nat.factorial_pos u) (map_prod_pos us Nat.factorial Nat.factorial_pos)]
    exact add_le_add (lo u List.mem_cons_self)
      (ih fun y hy => lo y (List.mem_cons_of_mem _ hy))

private theorem paired_sum {R P : ℕ} {D : ℝ} (xs : List (ℕ × ℕ))
    (hi : ∀ x ∈ xs, charge R P (block x.2 (x.1-x.2)) ≤ D) :
    charge R P (xs.map fun x => block x.2 (x.1-x.2)).prod ≤ (xs.length : ℝ) * D := by
  induction xs with
  | nil => simp [charge, paid, v]
  | cons x xs ih =>
    have hpos := map_prod_pos xs (fun y => block y.2 (y.1-y.2)) (fun _ => block_pos _ _)
    rw [List.map_cons, List.prod_cons, charge_mul R P (block_pos _ _) hpos,
      List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm (_ * D) D]
    exact add_le_add (hi x List.mem_cons_self)
      (ih fun y hy => hi y (List.mem_cons_of_mem _ hy))

/-- The residual index sum is controlled by one interval allowance per pair. -/
theorem sum_bound {R P : ℕ} {D : ℝ} (xs : List (ℕ × ℕ)) (us : List ℕ)
    (hgap : ∀ x ∈ xs, x.2 + 2 ≤ x.1)
    (heq : (xs.map fun x => x.1.factorial).prod =
      (xs.map fun x => x.2.factorial).prod * (us.map Nat.factorial).prod)
    (lo : ∀ u ∈ us, (u : ℝ)/40 ≤ charge R P u.factorial)
    (hi : ∀ x ∈ xs, charge R P (block x.2 (x.1-x.2)) ≤ D) :
    (us.sum : ℝ) ≤ 40 * xs.length * D := by
  have h := residual_sum us lo
  rw [← equality_blocks xs us hgap heq] at h
  linarith only [h.trans (paired_sum xs hi)]

end Ordered
