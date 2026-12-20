module

public import Hickerson.Residues
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum.DivMod

@[expose] public section

/-! # Exact multiplicities in the three admissible families

The prime equations count the arguments in an arbitrary list. They do
not require sorting, nor an assumption about the number of largest
arguments. The reverse implication uses the base factorial identities.
-/

namespace AllPowers

open Finset

/-- The parameter counts copies of 4 at index 9 and copies of 6 at index 10. -/
def Families (n e : ℕ) (l : List ℕ) : Prop :=
  (n = 9 ∧ ∃ j : ℕ, 2*j ≤ e ∧
    l.Perm (List.replicate e 7 ++ List.replicate (e-2*j) 2 ++
      List.replicate (2*e-j) 3 ++ List.replicate j 4)) ∨
  (n = 10 ∧ ∃ j : ℕ, j ≤ e ∧
    l.Perm (List.replicate e 7 ++ List.replicate (e-j) 3 ++
      List.replicate (e-j) 5 ++ List.replicate j 6)) ∨
  (n = 16 ∧ l.Perm (List.replicate e 14 ++ List.replicate e 2 ++ List.replicate e 5))

variable {n e : ℕ} {l : List ℕ}

/-- Four terms suffice in Legendre's formula at every index up to 16. -/
private def coeff (p u : ℕ) : ℕ := u/p + u/p^2 + u/p^3 + u/p^4

private lemma coeff_eq {p u : ℕ} (hp : p.Prime) (hu : u ≤ 16) :
    u.factorial.factorization p = coeff p u := by
  have ht : u < p^5 := lt_of_lt_of_le (show u < 2^5 by omega)
    (Nat.pow_le_pow_left hp.two_le 5)
  rw [Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow' (by decide) ht),
    show Ico 1 5 = ({1,2,3,4} : Finset ℕ) by decide]
  simp [coeff, add_assoc]

private lemma row (hn : n ≤ 16) (hl : ∀ u ∈ l, 2 ≤ u ∧ u + 2 ≤ n)
    (eq : n.factorial ^ e = (l.map Nat.factorial).prod) {p : ℕ} (hp : p.Prime) :
    e * coeff p n = ∑ u ∈ range (n-1), l.count u * coeff p u := by
  have sub : l.toFinset ⊆ range (n-1) := by
    intro x hx
    have := hl x (List.mem_toFinset.mp hx)
    exact mem_range.mpr (by omega)
  have hprod : n.factorial ^ e = ∏ u ∈ range (n-1), u.factorial ^ l.count u := by
    rw [eq, Finset.prod_list_map_count]
    exact Finset.prod_subset sub fun x _ hx => by
      rw [List.count_eq_zero_of_not_mem (mt List.mem_toFinset.mpr hx), pow_zero]
  have hne : ∀ u ∈ range (n-1), u.factorial ^ l.count u ≠ 0 :=
    fun u _ => pow_ne_zero _ (Nat.factorial_ne_zero u)
  calc
    _ = (n.factorial ^ e).factorization p := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, coeff_eq hp hn]
    _ = _ := by
      rw [hprod, Nat.factorization_prod_apply hne]
      refine sum_congr rfl fun u hu => ?_
      have := mem_range.mp hu
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, coeff_eq hp (by omega)]

private lemma perm_of_counts {r : List ℕ} (hl : ∀ u ∈ l, 2 ≤ u ∧ u + 2 ≤ n)
    (hr : ∀ u ∈ r, 2 ≤ u ∧ u + 2 ≤ n)
    (hc : ∀ u : ℕ, 2 ≤ u → u + 2 ≤ n → l.count u = r.count u) : l.Perm r := by
  apply List.perm_iff_count.mpr
  intro u
  by_cases hu : 2 ≤ u ∧ u + 2 ≤ n
  · exact hc u hu.1 hu.2
  · rw [List.count_eq_zero_of_not_mem (mt (hl u) hu),
        List.count_eq_zero_of_not_mem (mt (hr u) hu)]

private lemma nine (hl : ∀ u ∈ l, 2 ≤ u ∧ u + 2 ≤ 9)
    (eq : (9 : ℕ).factorial ^ e = (l.map Nat.factorial).prod) : Families 9 e l := by
  have h₂ := row (by decide) hl eq (by decide : Nat.Prime 2)
  have h₃ := row (by decide) hl eq (by decide : Nat.Prime 3)
  have h₅ := row (by decide) hl eq (by decide : Nat.Prime 5)
  have h₇ := row (by decide) hl eq (by decide : Nat.Prime 7)
  norm_num [sum_range_succ, coeff] at h₂ h₃ h₅ h₇
  refine Or.inl ⟨rfl, l.count 4, by omega, perm_of_counts hl ?_ ?_⟩
  · intro u hu
    simp only [List.mem_append, List.mem_replicate] at hu
    omega
  · intro u hu hun
    have : u ≤ 7 := by omega
    interval_cases u <;> simp [List.count_replicate] <;> omega

private lemma ten (hl : ∀ u ∈ l, 2 ≤ u ∧ u + 2 ≤ 10)
    (eq : (10 : ℕ).factorial ^ e = (l.map Nat.factorial).prod) : Families 10 e l := by
  have h₂ := row (by decide) hl eq (by decide : Nat.Prime 2)
  have h₃ := row (by decide) hl eq (by decide : Nat.Prime 3)
  have h₅ := row (by decide) hl eq (by decide : Nat.Prime 5)
  have h₇ := row (by decide) hl eq (by decide : Nat.Prime 7)
  norm_num [sum_range_succ, coeff] at h₂ h₃ h₅ h₇
  refine Or.inr (Or.inl ⟨rfl, l.count 6, by omega, perm_of_counts hl ?_ ?_⟩)
  · intro u hu
    simp only [List.mem_append, List.mem_replicate] at hu
    omega
  · intro u hu hun
    have : u ≤ 8 := by omega
    interval_cases u <;> simp [List.count_replicate] <;> omega

private lemma sixteen (hl : ∀ u ∈ l, 2 ≤ u ∧ u + 2 ≤ 16)
    (eq : (16 : ℕ).factorial ^ e = (l.map Nat.factorial).prod) : Families 16 e l := by
  have h₂ := row (by decide) hl eq (by decide : Nat.Prime 2)
  have h₃ := row (by decide) hl eq (by decide : Nat.Prime 3)
  have h₅ := row (by decide) hl eq (by decide : Nat.Prime 5)
  have h₇ := row (by decide) hl eq (by decide : Nat.Prime 7)
  have h₁₁ := row (by decide) hl eq (by decide : Nat.Prime 11)
  have h₁₃ := row (by decide) hl eq (by decide : Nat.Prime 13)
  norm_num [sum_range_succ, coeff] at h₂ h₃ h₅ h₇ h₁₁ h₁₃
  refine Or.inr (Or.inr ⟨rfl, perm_of_counts hl ?_ ?_⟩)
  · intro u hu
    simp only [List.mem_append, List.mem_replicate] at hu
    omega
  · intro u hu hun
    have : u ≤ 14 := by omega
    interval_cases u <;> simp [List.count_replicate] <;> omega

/-- Every member of a family gives the required factorial identity, in any order. -/
theorem ofFamilies (h : Families n e l) :
    n.factorial ^ e = (l.map Nat.factorial).prod := by
  rcases h with ⟨rfl, j, hj, hp⟩ | ⟨rfl, j, hj, hp⟩ | ⟨rfl, hp⟩
  · rw [(hp.map Nat.factorial).prod_eq]
    simp only [List.map_append, List.map_replicate, List.prod_append, List.prod_replicate]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [show 2*j+k-2*j = k by omega, show 2*(2*j+k)-j = 3*j+2*k by omega]
    have one : (9 : ℕ).factorial = (7 : ℕ).factorial * (2 : ℕ).factorial * (3 : ℕ).factorial^2 := by decide +kernel
    have two : (9 : ℕ).factorial^2 = (7 : ℕ).factorial^2 * (3 : ℕ).factorial^3 * (4 : ℕ).factorial :=
      by decide +kernel
    calc
      _ = ((9 : ℕ).factorial ^ 2)^j * (9 : ℕ).factorial^k := by rw [pow_add, pow_mul]
      _ = _ := by rw [two, one]; simp only [pow_add, pow_mul, mul_pow]; ac_rfl
  · rw [(hp.map Nat.factorial).prod_eq]
    simp only [List.map_append, List.map_replicate, List.prod_append, List.prod_replicate]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [show j+k-j = k by omega]
    have one : (10 : ℕ).factorial = (7 : ℕ).factorial * (6 : ℕ).factorial := by decide +kernel
    have two : (10 : ℕ).factorial = (7 : ℕ).factorial * (3 : ℕ).factorial * (5 : ℕ).factorial := by decide +kernel
    rw [pow_add, congrArg (fun x : ℕ => x^j) one, two]
    simp only [pow_add, mul_pow]
    ac_rfl
  · rw [(hp.map Nat.factorial).prod_eq]
    simp only [List.map_append, List.map_replicate, List.prod_append, List.prod_replicate]
    have one : (16 : ℕ).factorial = (14 : ℕ).factorial * (2 : ℕ).factorial * (5 : ℕ).factorial :=
      by decide +kernel
    rw [one, mul_pow, mul_pow]

/-- All multiplicities at 9, 10 and 16 for every positive exponent. -/
theorem families (hn : n = 9 ∨ n = 10 ∨ n = 16) (_he : 0 < e)
    (hl : ∀ u ∈ l, 2 ≤ u ∧ u + 2 ≤ n) :
    n.factorial ^ e = (l.map Nat.factorial).prod ↔ Families n e l := by
  refine ⟨fun eq => ?_, ofFamilies⟩
  rcases hn with rfl | rfl | rfl
  · exact nine hl eq
  · exact ten hl eq
  · exact sixteen hl eq

end AllPowers
