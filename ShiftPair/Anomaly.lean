module

public import ShiftPair.Offsets
public import ShiftPair.Orders
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

/-!
Appendix K §3. Two large prime powers cannot simultaneously occur within the window.
Subtract the radical from the full logarithm before bounding log(ab). Its remaining
coefficient is positive, so the simple upper bound log(ab) ≤ 2 log n suffices.
-/

namespace Hickerson.ShiftPair
noncomputable section
set_option autoImplicit false

open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

private theorem log_two_le : log 2 ≤ 1 := by
  linarith only [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

/-- The tangent bound for log at one million. -/
theorem log_height_le {H : ℝ} (hH : 1000000 ≤ H) : log H ≤ H / 50000 := by
  have hp : 0 < H := by linarith only [hH]
  have hM := log_le_log (show (0 : ℝ) < 1000000 by norm_num)
    (show (1000000 : ℝ) ≤ 2 ^ 20 by norm_num)
  rw [log_pow, Nat.cast_ofNat] at hM
  have h := log_le_sub_one_of_pos (show 0 < H / 1000000 by positivity)
  rw [log_div hp.ne' (by norm_num)] at h
  linarith only [hH, h, hM, log_two_le]

private theorem small_prime {p : ℕ} {H : ℝ}
    (hH : 1000000 ≤ H) (hp : p.Prime) (hp' : (p : ℝ) ≤ 2 * H) :
    log p ≤ 1 + H / 50000 := by
  have h := log_le_log (by exact_mod_cast hp.pos) hp'
  rw [log_mul (by norm_num) (by linarith only [hH])] at h
  linarith only [h, log_two_le, log_height_le hH]

private theorem distance {i j : ℕ} {H : ℝ}
    (hH : 1000000 ≤ H) (hi : (i : ℝ) ≤ H ^ 4) (hj : (j : ℝ) ≤ H ^ 4)
    (hne : i ≠ j) : log |(i : ℝ) - j| ≤ 4 * (H / 50000) := by
  have hpos : 0 < |(i : ℝ) - j| :=
    abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne))
  have hle : |(i : ℝ) - j| ≤ H ^ 4 := by
    rw [abs_le]
    constructor <;> linarith only [hi, hj, Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]
  have h := log_le_log hpos hle
  rw [log_pow, Nat.cast_ofNat] at h
  linarith only [h, log_height_le hH]

private theorem arithmetic {A G E H R S P Q : ℝ} (hH : 1000000 ≤ H)
    (ha : A ≤ 2 * H) (hg : 0 ≤ G) (he : E ≤ 4 * (H / 50000))
    (hp : P ≤ 1 + H / 50000) (hq : Q ≤ 1 + H / 50000)
    (h₁ : 47 / 100 * (A - 2 * G) ≤ 2 / 3 * H + 12 + 2 * (E - G) + 1304 / 1000 * R)
    (h₂ : S + R ≤ A + P + Q) : S < 1791 / 1000 * H := by
  linarith only [hH, ha, hg, he, hp, hq, h₁, h₂]

/-- A pointwise version that also works if the two offsets coincide. -/
theorem orders_of_global (global : Global Shape.Local) {n p q i j : ℕ}
    (hH : (1000000 : ℝ) ≤ log n) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp' : (p : ℝ) ≤ 2 * log n) (hq' : (q : ℝ) ≤ 2 * log n)
    (hi : (i : ℝ) ≤ (log n) ^ 4) (hj : (j : ℝ) ≤ (log n) ^ 4) :
    (padicValNat p (n - i) : ℝ) * log p + (padicValNat q (n - j) : ℝ) * log q <
      1791 / 1000 * log n := by
  have ha : 0 < n - i := Nat.sub_pos_of_lt (offset_lt hH hi)
  have hb : 0 < n - j := Nat.sub_pos_of_lt (offset_lt hH hj)
  have har : 0 < ((n - i : ℕ) : ℝ) := by exact_mod_cast ha
  have hbr : 0 < ((n - j : ℕ) : ℝ) := by exact_mod_cast hb
  have hlog₁ : log (n - i : ℕ) ≤ log n := log_le_log har (by exact_mod_cast Nat.sub_le n i)
  have hlog₂ : log (n - j : ℕ) ≤ log n := log_le_log hbr (by exact_mod_cast Nat.sub_le n j)
  by_cases hne : i = j
  · subst j
    exact (same_offset_orders _ hp hq hpq).trans_lt (by linarith only [hlog₁, hH])
  have hval := two_offset_orders ha.ne' hb.ne' hp hq hpq
  have hdist := distance hH hi hj hne
  have hg : 1 ≤ ((n - i).gcd (n - j) : ℝ) := by
    exact_mod_cast Nat.gcd_pos_of_pos_left (n - j) ha
  have hg0 : ((n - i).gcd (n - j) : ℝ) ≠ 0 := by linarith only [hg]
  have hab : (0 : ℝ) < (((n - i) * (n - j) : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos ha hb
  have he : 0 < |(i : ℝ) - j| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne))
  have hpair := offsets_of_global global n i j hH hi hj hne
  dsimp only at hpair
  rw [log_div hab.ne' (pow_ne_zero 2 hg0), log_pow, Nat.cast_ofNat, log_div he.ne' hg0] at hpair
  have hup : log (((n - i) * (n - j) : ℕ) : ℝ) ≤ 2 * log n := by
    rw [Nat.cast_mul, log_mul har.ne' hbr.ne', two_mul]
    exact add_le_add hlog₁ hlog₂
  exact arithmetic hH hup (log_nonneg hg) hdist (small_prime hH hp hp')
    (small_prime hH hq hq') hpair hval

/-- All nonnegative integer offsets at most (log n)^4, including the endpoint. -/
def windowSet (n : ℕ) : Finset ℕ := Finset.range (⌊(log n) ^ 4⌋₊ + 1)

theorem mem_windowSet {i n : ℕ} : i ∈ windowSet n ↔ (i : ℝ) ≤ (log n) ^ 4 := by
  rw [windowSet, Finset.mem_range, Nat.lt_succ_iff, Nat.le_floor_iff (by positivity)]

theorem window_nonempty (n : ℕ) : (windowSet n).Nonempty :=
  ⟨0, mem_windowSet.mpr (by simp only [Nat.cast_zero]; positivity)⟩

/-- The maximal height fraction α_p over all offsets in the window. -/
def alpha (n p : ℕ) : ℝ :=
  (windowSet n).sup' (window_nonempty n)
    (fun i => (padicValNat p (n - i) : ℝ) * log p / log n)

theorem alpha_attained (n p : ℕ) :
    ∃ i : ℕ, (i : ℝ) ≤ (log n) ^ 4 ∧
      alpha n p = (padicValNat p (n - i) : ℝ) * log p / log n := by
  unfold alpha
  obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_sup' (window_nonempty n)
    (fun i => (padicValNat p (n - i) : ℝ) * log p / log n)
  exact ⟨i, mem_windowSet.mp hi, h⟩

theorem le_alpha {n i : ℕ} (p : ℕ) (hi : (i : ℝ) ≤ (log n) ^ 4) :
    (padicValNat p (n - i) : ℝ) * log p / log n ≤ alpha n p :=
  Finset.le_sup' (fun j => (padicValNat p (n - j) : ℝ) * log p / log n) (mem_windowSet.mpr hi)

theorem alpha_pair_of_global (global : Global Shape.Local) {n p q : ℕ}
    (hH : (1000000 : ℝ) ≤ log n) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp' : (p : ℝ) ≤ 2 * log n) (hq' : (q : ℝ) ≤ 2 * log n) :
    alpha n p + alpha n q < 1791 / 1000 := by
  obtain ⟨i, hi, h₁⟩ := alpha_attained n p
  obtain ⟨j, hj, h₂⟩ := alpha_attained n q
  rw [h₁, h₂, ← add_div, div_lt_iff₀ (by linarith only [hH] : 0 < log n)]
  exact orders_of_global global hH hp hq hpq hp' hq' hi hj

end
end Hickerson.ShiftPair
