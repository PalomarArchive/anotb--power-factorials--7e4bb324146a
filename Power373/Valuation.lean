module

public import Power373.ValuationFactorial

@[expose] public section

/-! Valuations of descending products. The factorial accounts for all
but a possible exceptional term at each prime. A hit among the first
terms gives a separate lower bound, even for primes larger than the length. -/

noncomputable section
open Real Finset Hickerson Hickerson.Transfer
namespace Power373
variable {n : ℕ}

theorem v_block_upper {p d : ℕ} (hp : p.Prime) (hd : 2 ≤ d) (hn : 2*d ≤ n) :
    v p (block n d) ≤ (d : ℝ) / (p-1 : ℝ) + log n / log p := by
  obtain ⟨r, hr, h⟩ := block_factorization_bound (by omega : 0 < d) (by omega : d ≤ n) hp
  have he : p ^ (n-r).factorization p ≤ n :=
    (Nat.le_of_dvd (by omega : 0 < n-r) (Nat.ordProj_dvd (n-r) p)).trans (Nat.sub_le n r)
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  calc
    _ ≤ v p (n-r) + v p (d-1).factorial := by unfold v; exact_mod_cast h
    _ ≤ log n / log p + (d : ℝ) / (p-1 : ℝ) := by
      refine add_le_add (pow_log_bound hp he) ((v_fac_upper hp _).trans ?_)
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (sub_nonneg.mpr hp'.le)
    _ = _ := add_comm _ _

private theorem fac_dvd_block (n d : ℕ) : d.factorial ∣ block n d := by
  rw [block, ← Nat.descFactorial_eq_prod_range]
  exact Nat.factorial_dvd_descFactorial n d

theorem v_block_lower {p d : ℕ} (hp : p.Prime) (hd : 2 ≤ d) (hn : 2*d ≤ n) :
    v p d.factorial ≤ v p (block n d) := by
  apply Nat.cast_le.mpr
  apply (hp.pow_dvd_iff_le_factorization (block_ne (by omega : d ≤ n))).mp
  exact (Nat.ordProj_dvd d.factorial p).trans (fac_dvd_block n d)

private theorem split_val {p j d : ℕ} (hd : j ≤ d) (hn : d ≤ n) :
    v p (block n d) = v p (block n j) + v p (block (n-j) (d-j)) := by
  have h : block n d = block n j * block (n-j) (d-j) := by
    rw [← block_add, Nat.add_sub_of_le hd]
  rw [h, v_add p _ _ (block_ne (hd.trans hn)) (block_ne (by omega))]

theorem v_block_early {p d : ℕ} (hp : p.Prime) (hd : 2 ≤ d) (hn : 2*d ≤ n)
    (hf : p ∣ block n 2) (hle : d ≤ p) : v p (block n d) = v p (block n 2) := by
  have h : ¬p ∣ block (n-2) (d-2) := by
    intro ht
    have h₁ := hits_pos (by omega : 2 ≤ n) hp hf
    have h₂ := hits_pos (by omega : d-2 ≤ n-2) hp ht
    have hu := hits_le (n := n) (d := 2+(d-2)) (by omega) hp.pos
    rw [Nat.div_eq_of_lt (by omega : 2+(d-2)-1 < p), hits_add] at hu
    omega
  rw [split_val hd (by omega)]
  have hv : v p (block (n-2) (d-2)) = 0 := by
    rw [v, Nat.factorization_eq_zero_of_not_dvd h, Nat.cast_zero]
  rw [hv, add_zero]

theorem v_repeat {p j d : ℕ} (hp : p.Prime) (hj : 2 ≤ j) (hd : j ≤ d)
    (hn : 2*d ≤ n) (hf : p ∣ block n j) :
    (d : ℝ) - j ≤ (p : ℝ) * v p (block n d) ∧ 1 ≤ v p (block n d) := by
  have h₁ := v_one_of_dvd hp (block_ne (by omega : j ≤ n)) hf
  have h₂ : (((d-j) / p : ℕ) : ℝ) ≤ v p (block (n-j) (d-j)) := by
    apply Nat.cast_le.mpr
    apply (hp.pow_dvd_iff_le_factorization (block_ne (by omega : d-j ≤ n-j))).mp
    exact (pow_div_dvd_factorial _ _ hp).trans (fac_dvd_block _ _)
  rw [split_val hd (by omega)]
  constructor
  · have h : ((d-j : ℕ) : ℝ) ≤ (p : ℝ) * ((((d-j) / p : ℕ) : ℝ) + 1) := by
      exact_mod_cast (Nat.lt_mul_div_succ (d-j) hp.pos).le
    rw [Nat.cast_sub hd] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  · exact h₁.trans (le_add_of_nonneg_right (v_nonneg _ _))

end Power373
