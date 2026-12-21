module

public import Separated.Primitive
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

/-! # Factorials of primes common to a family of divisors -/

namespace Separated

/-- Peel off the final multiple of q. The remaining factorial contains
both the previous factorial and a copy of (q−1)! by a binomial coefficient. -/
private theorem grouped_factorials {q : ℕ} (hq : 0 < q) (t : ℕ) :
    q.factorial ^ t * t.factorial ∣ (q * t).factorial := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := (mul_dvd_mul ih (dvd_refl (q-1).factorial)).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add (q*t) (q-1))
    have hqfac : q.factorial = q * (q-1).factorial := by
      simpa [Nat.sub_add_cancel hq] using Nat.factorial_succ (q-1)
    calc
      _ = (q * (t+1)) * ((q.factorial ^ t * t.factorial) * (q-1).factorial) := by
        rw [pow_succ, Nat.factorial_succ, hqfac]
        ac_rfl
      _ ∣ (q * (t+1)) * (q*t + (q-1)).factorial := mul_dvd_mul_left _ h
      _ = _ := by
        have he : q * (t+1) = q*t + (q-1) + 1 := by rw [Nat.mul_succ]; omega
        rw [he, Nat.factorial_succ]

/-- Each occurrence of the prime q in u! pays for a full factor q!. -/
theorem factorial_power_dvd_factorial {q : ℕ} (hq : q.Prime) (u : ℕ) :
    q.factorial ^ u.factorial.factorization q ∣ u.factorial := by
  let : Fact q.Prime := ⟨hq⟩
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases hu : u = 0
    · simp [hu]
    have hv : u.factorial.factorization q =
        (u/q).factorial.factorization q + u/q := by
      rw [← Nat.factorization_factorial_mul hq, Nat.factorization_def _ hq,
        Nat.factorization_def _ hq, padicValNat_mul_div_factorial]
    have hd := ih (u/q) (Nat.div_lt_self (Nat.pos_of_ne_zero hu) hq.one_lt)
    rw [hv, add_comm, pow_add]
    exact (mul_dvd_mul_left _ hd).trans
      ((grouped_factorials hq.pos _).trans (Nat.factorial_dvd_factorial (Nat.mul_div_le u q)))

theorem facProd_pos (s : Multiset ℕ) : 0 < facProd s := by
  apply Multiset.prod_pos
  intro a ha
  obtain ⟨u, _, rfl⟩ := Multiset.mem_map.mp ha
  exact Nat.factorial_pos _

theorem facProd_cons (u : ℕ) (s : Multiset ℕ) :
    facProd (u ::ₘ s) = u.factorial * facProd s := by simp [facProd]

theorem factorial_power_dvd_facProd {q : ℕ} (hq : q.Prime) (us : Multiset ℕ) :
    q.factorial ^ (facProd us).factorization q ∣ facProd us := by
  induction us using Multiset.induction_on with
  | empty => simp [facProd]
  | cons u us ih =>
    rw [facProd_cons, Nat.factorization_mul (Nat.factorial_ne_zero _) (facProd_pos us).ne',
      Finsupp.add_apply, pow_add]
    exact mul_dvd_mul (factorial_power_dvd_factorial hq u) ih

/-- Suppose every block divides U and contains q, and the product of
the blocks is a product of factorials. Cancel the common exponent to
obtain divisibility by q! in U itself. -/
theorem common_factorial_dvd {α : Type*} {bs : Multiset α} {us : Multiset ℕ}
    {f : α → ℕ} {q U : ℕ} (hq : q.Prime) (hne : bs ≠ 0)
    (eq : (bs.map f).prod = facProd us)
    (hit : ∀ b ∈ bs, q ∣ f b) (sub : ∀ b ∈ bs, f b ∣ U) :
    q.factorial ∣ U := by
  have hlo : q ^ bs.card ∣ facProd us := by
    rw [← eq]
    simpa using Multiset.prod_dvd_prod_of_dvd (S := bs) (fun _ => q) f hit
  have hhi : facProd us ∣ U ^ bs.card := by
    rw [← eq]
    simpa using Multiset.prod_dvd_prod_of_dvd (S := bs) f (fun _ => U) sub
  have he := (hq.pow_dvd_iff_le_factorization (facProd_pos us).ne').mp hlo
  apply (Nat.pow_dvd_pow_iff (Multiset.card_pos.mpr hne).ne').mp
  exact (pow_dvd_pow q.factorial he).trans ((factorial_power_dvd_facProd hq us).trans hhi)

end Separated
