module

public import Power373.Base

@[expose] public section

noncomputable section
open Real Finset Hickerson
namespace Power373

theorem v_add (p : ℕ) : IsAdd (v p) := by
  intro a b ha hb
  simp only [v, Nat.factorization_mul ha hb, Finsupp.add_apply, Nat.cast_add]

theorem v_nonneg (p m : ℕ) : 0 ≤ v p m := Nat.cast_nonneg _

theorem v_one_of_dvd {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) (h : p ∣ m) : 1 ≤ v p m := by
  have hx : 1 ≤ m.factorization p := (hp.pow_dvd_iff_le_factorization hm).mp (by simpa using h)
  unfold v
  exact_mod_cast hx

theorem v_fac_zero {p a : ℕ} (hp : p.Prime) (ha : a < p) : v p a.factorial = 0 := by
  have hn : ¬p ∣ a.factorial := fun hd => ha.not_ge (hp.dvd_factorial.mp hd)
  rw [v, Nat.factorization_eq_zero_of_not_dvd hn, Nat.cast_zero]

end Power373
