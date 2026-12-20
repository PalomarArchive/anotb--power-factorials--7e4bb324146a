module

public import Hickerson.ThetaCore
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

namespace Hickerson.Theta
open Finset

/- A sum of rounded binary logarithms is bounded by the binary
   logarithm of the product, with at most one unit per summand. -/
theorem rounded_upper (u : Finset ℕ) (hu : ∀ p ∈ u, 1 ≤ p) {k : ℕ}
    (h : ∏ p ∈ u, p ≤ 2 ^ k) :
    ∑ p ∈ u, wt p ≤ 256 * k + u.card := by
  have hsum : ∑ p ∈ u, (p^256).log2 ≤ k*256 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    rw [← prod_pow_eq_pow_sum, pow_mul]
    apply le_trans _ (Nat.pow_le_pow_left h 256)
    rw [← prod_pow]
    apply Finset.prod_le_prod
    exact fun p hp => Nat.log2_self_le (Nat.ne_of_gt (Nat.pow_pos (hu p hp)))
  simp only [wt, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  omega

theorem T_linear (n : ℕ) : T n ≤ 514 * n := by
  by_cases h : n = 0
  · simp [h, T_zero]
  let u := (range (n+1)).filter (fun p => 5 ≤ p ∧ p.Prime)
  have hp : ∀ p ∈ u, 1 ≤ p := fun p h => (mem_filter.mp h).2.2.one_le
  have hm : ∏ p ∈ u, p ≤ primorial n := by
    unfold primorial
    apply prod_le_prod_of_subset_of_one_le
    · intro p h
      exact mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.2⟩
    · exact fun p hp _ => (mem_filter.mp hp).2.one_le
  have hb : primorial n ≤ 2^(2*n) := by
    rw [pow_mul]
    exact primorial_le_four_pow n
  have hc : u.card ≤ n+1 := (card_filter_le _ _).trans_eq (card_range _)
  exact (rounded_upper u hp (hm.trans hb)).trans (by omega)

theorem T_even_upper (k : ℕ) : T (k+k) ≤ T k + 257 * (k+k) + 1 := by
  let u := (range (k+k+1)).filter (fun p => 5 ≤ p ∧ p.Prime)
  let v := u.filter (fun p => ¬ p ≤ k)
  have hu : u.filter (fun p => p ≤ k) =
      (range (k+1)).filter (fun p => 5 ≤ p ∧ p.Prime) := by
    ext p
    simp only [u, mem_filter, mem_range]
    constructor
    · exact fun h => ⟨by omega, h.1.2⟩
    · exact fun h => ⟨⟨by omega, h.2⟩, by omega⟩
  have ht : T (k+k) = T k + ∑ p ∈ v, wt p := by
    have h := sum_filter_add_sum_filter_not u (fun p => p ≤ k) wt
    rw [hu] at h
    exact h.symm
  have hp : ∀ p ∈ v, p.Prime :=
    fun p h => (mem_filter.mp (mem_filter.mp h).1).2.2
  have hprod : (∏ p ∈ v, p) ∣ Nat.choose (k+k) k := by
    refine prod_primes_dvd _ (fun p hp' => (hp p hp').prime) fun p hp' => ?_
    have hkp : k < p := lt_of_not_ge (mem_filter.mp hp').2
    have hpk := mem_range.mp (mem_filter.mp (mem_filter.mp hp').1).1
    exact (hp p hp').dvd_choose_add hkp hkp (Nat.le_of_lt_succ hpk)
  have hcard : v.card ≤ k+k+1 := (card_filter_le _ _).trans
    ((card_filter_le _ _).trans_eq (card_range _))
  have hle := Nat.le_of_dvd (Nat.choose_pos (Nat.le_add_right k k)) hprod
  have hw := rounded_upper v (fun p hv => (hp p hv).one_le)
    (hle.trans (Nat.choose_le_two_pow _ _))
  omega

theorem wt_upper {n m : ℕ} (h : n ≤ m) (hm : 0 < m) : wt n ≤ 256 * (m.log2+1) := by
  by_cases hn : n = 0
  · rw [hn, wt]
    have hx : Nat.log2 (0^256) = 0 := by simp
    omega
  have hlt : n < 2^(m.log2+1) :=
    h.trans_lt ((Nat.log2_eq_iff hm.ne').mp rfl).2
  have hx : n^256 < 2^((m.log2+1)*256) := by
    rw [pow_mul]
    exact Nat.pow_lt_pow_left hlt (by decide)
  have hl := (Nat.log2_lt (pow_ne_zero 256 hn)).mpr hx
  unfold wt
  omega

theorem T_step {n m : ℕ} (h : n ≤ m) (hm : 0 < m) :
    T n ≤ T (n/2) + 257*n + 257*(m.log2+1) := by
  have h0 := T_even_upper (n/2)
  rcases show n = n/2+n/2 ∨ n = n/2+n/2+1 by omega with ha | ha
  · rw [← ha] at h0
    omega
  · have h1 := T_succ (n/2+n/2)
    rw [← ha] at h1
    have hw := wt_upper h hm
    split at h1 <;> omega

theorem reps_upper {d : ℕ} (hd : 2 ≤ d) : reps d ≤ 514 * (d*d) := by
  let u := (range d).filter (fun p => 5 ≤ p ∧ p.Prime)
  have hu : T (d-1) = ∑ p ∈ u, wt p := by
    rw [T, Nat.sub_add_cancel (by omega : 1 ≤ d)]
  have h : reps d ≤ d * T (d-1) := by
    rw [hu, mul_sum]
    apply sum_le_sum
    exact fun p _ => Nat.mul_le_mul_right _ ((Nat.div_le_self _ _).trans (Nat.sub_le d 1))
  apply h.trans
  have h' : T (d-1) ≤ 514*d := (T_linear _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  rw [← Nat.mul_assoc, Nat.mul_comm 514 d, Nat.mul_assoc]
  exact Nat.mul_le_mul_left d h'

theorem power_lower (r : ℕ) (h : 16 ≤ r) : 128 * ((r+1)*(r+1)) ≤ 2^r := by
  induction r, h using Nat.le_induction with
  | base => decide
  | succ r h ih =>
    rw [pow_succ]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at ih ⊢
    have hh := Nat.mul_le_mul_right r h
    omega

def saved (a : ℕ) : ℕ :=
  (rebates.map (fun t => t.2 * T (a / t.1))).sum

theorem saved_bound (a d : ℕ) :
    saved a ≤ (rebates.map (fun t => t.2 * (T (a / t.1) - T (d - 1)))).sum
      + 1304 * T (d-1) := by
  have aux (l : List (ℕ × ℕ)) :
      (l.map (fun t => t.2 * T (a / t.1))).sum ≤
        (l.map (fun t => t.2 * (T (a / t.1) - T (d - 1)))).sum +
        (l.map Prod.snd).sum * T (d-1) := by
    induction l with
    | nil => simp
    | cons t l ih =>
      have h := Nat.mul_le_mul_left t.2 (show T (a / t.1) ≤
        T (a / t.1) - T (d-1) + T (d-1) by omega)
      rw [Nat.mul_add] at h
      simp only [List.map_cons, List.sum_cons, Nat.add_mul]
      omega
  exact aux rebates

theorem cost_upper (a b d : ℕ) :
    cost a b d ≤ 15*(s d / 2)*1000*256 + 1304*(T b + reps d + T (d-1)) - saved a := by
  have h := saved_bound a d
  unfold cost
  omega

/- The successive dyadic shells are charged at rates
   1304, 1007, 494, 77, 60 and 10. The remaining primes cost zero. -/
set_option maxHeartbeats 1000000 in
theorem dyadic (m : ℕ) (hm : 0 < m) :
    1304 * T m ≤ saved m + 499785*m + 758664*(m.log2+1) := by
  have h1 := T_step le_rfl hm
  have h2 := T_step (Nat.div_le_self m 2) hm
  have h4 := T_step (Nat.div_le_self m 4) hm
  have h8 := T_step (Nat.div_le_self m 8) hm
  have h16 := T_step (Nat.div_le_self m 16) hm
  have h32 := T_step (Nat.div_le_self m 32) hm
  simp only [Nat.div_div_eq_div_mul, Nat.reduceMul] at h2 h4 h8 h16 h32
  have h3 := T_mono (show m/4 ≤ m/3 by omega)
  have h5 := T_mono (show m/8 ≤ m/5 by omega)
  have h6 := T_mono (show m/8 ≤ m/6 by omega)
  have h10 := T_mono (show m/16 ≤ m/10 by omega)
  have h20 := T_mono (show m/32 ≤ m/20 by omega)
  have h30 := T_mono (show m/32 ≤ m/30 by omega)
  have h40 := T_mono (show m/64 ≤ m/40 by omega)
  simp only [saved, rebates, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero]
  omega

theorem lower_wt {r m : ℕ} (h : 2^r ≤ m) : 256*r + 1 ≤ wt m := by
  have hm : 0 < m := lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) h
  apply Nat.succ_le_succ
  rw [Nat.le_log2 (pow_ne_zero 256 hm.ne'), Nat.mul_comm 256 r, pow_mul]
  exact Nat.pow_le_pow_left h _

theorem exclude_large {n d m : ℕ} (h : Admissible n d m) (hd : 2 ≤ d)
    (hsize : d ≤ m.log2 + 1) : m < 65536 := by
  by_contra! hm
  have hp : 2^16 ≤ m := hm
  have hlog := (Nat.le_log2 (by omega : m ≠ 0)).mpr hp
  have hsq := (power_lower m.log2 hlog).trans (Nat.log2_self_le (by omega))
  have hd2 := Nat.mul_le_mul hsize hsize
  have hD := Nat.mul_le_mul_right (m.log2 + 1) (by omega : 16 ≤ m.log2+1)
  have hr := reps_upper hd
  have hs : s d / 2 ≤ d := by unfold s; omega
  have ht := T_linear (d-1)
  have hw := dyadic m (by omega)
  have hb := cost_upper m m d
  have hl := lower_wt hp
  have hc := (h m m (by omega) le_rfl le_rfl).1
  have hl' := Nat.mul_le_mul_left m (by omega : 3726 ≤ wt m - 1 - 370)
  omega

end Hickerson.Theta
