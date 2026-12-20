module

public import Power373.ValuationBasic

@[expose] public section

/-! Legendre's formula compares distinct primes term by term. Its digit-sum
form bounds the error for each individual prime. -/

noncomputable section
open Real Finset Hickerson
namespace Power373

theorem v_fac_anti {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (a : ℕ) :
    v q a.factorial ≤ v p a.factorial := by
  unfold v
  apply Nat.cast_le.mpr
  rw [Nat.factorization_factorial hq (Nat.lt_succ_of_le (Nat.log_le_self q a)),
      Nat.factorization_factorial hp (Nat.lt_succ_of_le (Nat.log_le_self p a))]
  refine Finset.sum_le_sum fun i _ => (Nat.le_div_iff_mul_le (pow_pos hp.pos i)).mpr ?_
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpq.le i)).trans (Nat.div_mul_le_self _ _)

theorem v_fac_upper {p : ℕ} (hp : p.Prime) (a : ℕ) :
    v p a.factorial ≤ (a : ℝ) / (p-1 : ℝ) := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have h : (p - 1) * a.factorial.factorization p ≤ a := by
    rw [Nat.sub_one_mul_factorization_factorial hp]
    exact Nat.sub_le _ _
  rw [v, le_div_iff₀' (sub_pos.mpr hp'), ← Nat.cast_one (R := ℝ), ← Nat.cast_sub hp.pos]
  exact_mod_cast h

theorem pow_log_bound {p n e : ℕ} (hp : p.Prime) (h : p ^ e ≤ n) :
    (e : ℝ) ≤ log n / log p := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have h' : (p : ℝ) ^ e ≤ n := by exact_mod_cast h
  rw [le_div_iff₀ (log_pos hp'), ← log_pow]
  exact log_le_log (pow_pos (zero_lt_one.trans hp') _) h'

private theorem digit_bound {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    (p.digits a).sum ≤ (p - 1) * (Nat.log p a + 1) := by
  have aux (s : List ℕ) (hs : ∀ x ∈ s, x < p) : s.sum ≤ (p - 1) * s.length := by
    induction s with
    | nil => simp
    | cons x xs ih =>
      rw [List.sum_cons, List.length_cons, Nat.mul_succ]
      have hx := hs x (by simp)
      have hxs := ih (fun y hy => hs y (List.mem_cons_of_mem x hy))
      omega
  rw [← Nat.length_digits p a hp.one_lt (Nat.ne_of_gt ha)]
  exact aux _ (fun _ h => Nat.digits_lt_base hp.one_lt h)

theorem v_fac_lower {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    (a : ℝ) / (p-1 : ℝ) - (1 + log a / log p) ≤ v p a.factorial := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hn : a ≤ (p - 1) * (a.factorial.factorization p + (Nat.log p a + 1)) := by
    rw [Nat.mul_add, Nat.sub_one_mul_factorization_factorial hp]
    have h := digit_bound hp ha
    omega
  have h : (a : ℝ) / (p - 1 : ℝ) ≤ v p a.factorial + ((Nat.log p a : ℝ) + 1) := by
    rw [v, div_le_iff₀' (sub_pos.mpr hp'), ← Nat.cast_one (R := ℝ), ← Nat.cast_sub hp.pos]
    exact_mod_cast hn
  have hl := pow_log_bound hp (Nat.pow_log_le_self p (Nat.ne_of_gt ha))
  linarith

end Power373
