module

public import Hickerson.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Factorial

@[expose] public section

namespace Hickerson

open Finset

theorem Case.lowDvd {n d m : ℕ} {l : List ℕ} (h : Case n d m l) {a : ℕ}
    (ha : a ≤ m) : a.factorial ∣ block n d := by
  rw [← h.prod]
  exact (Nat.factorial_dvd_factorial ha).trans (List.dvd_prod (List.mem_map_of_mem h.mem))

theorem Case.le_of_prime_dvd {n d m : ℕ} {l : List ℕ} (h : Case n d m l) {p : ℕ}
    (hp : p.Prime) (hb : p ∣ block n d) : p ≤ m := by
  rw [← h.prod] at hb
  have hle (s : List ℕ) (hs : ∀ a ∈ s, a ≤ m) (hs' : p ∣ (s.map Nat.factorial).prod) :
      p ≤ m := by
    induction s with
    | nil => exact (hp.not_dvd_one (by simpa using hs')).elim
    | cons a s ih =>
      rw [List.map_cons, List.prod_cons, hp.dvd_mul] at hs'
      rcases hs' with hd | hd
      · exact (hp.dvd_factorial.mp hd).trans (hs a (by simp))
      · exact ih (fun b hb => hs b (List.mem_cons_of_mem _ hb)) hd
  exact hle l (fun a ha => (h.bounds a ha).2) hb

/-- Removing a term of maximal p-adic order leaves at most the order of (d−1)!.
Each remaining term contributes at most the order of its distance from that term.
The two sides together contribute at most the order of r! (d−1−r)!. -/
theorem block_factorization_bound {n d p : ℕ} (hd : 0 < d) (hdn : d ≤ n)
    (hp : p.Prime) : ∃ r < d, (block n d).factorization p ≤
        (n-r).factorization p + (d-1).factorial.factorization p := by
  let v : ℕ → ℕ := fun i => (n-i).factorization p
  obtain ⟨r, hr, hmax⟩ := exists_max_image (range d) v ⟨0, mem_range.mpr hd⟩
  have hrd := mem_range.mp hr
  have hv (i : ℕ) (hi : i < d) : p ^ v i ∣ n - r :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mpr (hmax i (mem_range.mpr hi))
  have hleft : ∑ i ∈ range r, v i ≤ r.factorial.factorization p := by
    rw [← Nat.descFactorial_self r, Nat.descFactorial_eq_prod_range,
      Nat.factorization_prod_apply (fun i hi => Nat.sub_ne_zero_of_lt (mem_range.mp hi))]
    refine sum_le_sum fun i hi => ?_
    have hir := mem_range.mp hi
    refine (hp.pow_dvd_iff_le_factorization (by omega)).mp ?_
    rw [show r - i = n - i - (n - r) by omega]
    exact Nat.dvd_sub (Nat.ordProj_dvd (n-i) p) (hv i (by omega))
  have hright : ∑ i ∈ range (d-1-r), v (r+1+i) ≤ (d-1-r).factorial.factorization p := by
    rw [Nat.factorial_eq_prod_range_add_one,
      Nat.factorization_prod_apply (fun i _ => Nat.succ_ne_zero i)]
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.mp hi
    refine (hp.pow_dvd_iff_le_factorization (by omega)).mp ?_
    rw [show i.succ = n - r - (n - (r+1+i)) by omega]
    exact Nat.dvd_sub (hv (r+1+i) (by omega)) (Nat.ordProj_dvd (n-(r+1+i)) p)
  have hfac := (Nat.factorization_le_iff_dvd
      (mul_ne_zero (Nat.factorial_ne_zero r) (Nat.factorial_ne_zero (d-1-r)))
      (Nat.factorial_ne_zero (d-1))).mpr
      (Nat.factorial_mul_factorial_dvd_factorial (by omega)) p
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
    Finsupp.add_apply] at hfac
  have hsum : (block n d).factorization p =
      (∑ i ∈ range r, v i) + v r + ∑ i ∈ range (d-1-r), v (r+1+i) := by
    have hne (i : ℕ) (hi : i ∈ range d) : n - i ≠ 0 :=
      Nat.sub_ne_zero_of_lt ((mem_range.mp hi).trans_le hdn)
    rw [block, Nat.factorization_prod_apply hne]
    change ∑ i ∈ range d, v i = _
    rw [← sum_range_succ, ← sum_range_add, show r + 1 + (d-1-r) = d by omega]
  exact ⟨r, hrd, hsum.le.trans (by change _ ≤ v r + _; omega)⟩

theorem Case.residue {n d m : ℕ} {l : List ℕ} (h : Case n d m l) (p e t : ℕ)
    (hp : p.Prime) (hv : p^(e+t) ∣ block n d) (ht : ¬p^(t+1) ∣ (d-1).factorial) :
    ∃ r : ℕ, r < d ∧ p^e ∣ n-r := by
  have hd := h.hd
  have hdn : d ≤ n := (Nat.le_add_left _ _).trans h.hnm
  obtain ⟨r, hr, hrb⟩ := block_factorization_bound (by omega : 0 < d) hdn hp
  have hn : block n d ≠ 0 := prod_ne_zero_iff.mpr fun i hi =>
    Nat.sub_ne_zero_of_lt ((mem_range.mp hi).trans_le hdn)
  rw [hp.pow_dvd_iff_le_factorization hn] at hv
  rw [hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)] at ht
  exact ⟨r, hr, (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)⟩

/-- A uniform residue test for all m ≥ a and d ≤ D. -/
theorem Case.residue_le {n d m : ℕ} {l : List ℕ} (h : Case n d m l)
    {a D : ℕ} (ha : a ≤ m) (hd : d ≤ D) (p e t : ℕ) (hp : p.Prime)
    (hv : p^(e+t) ∣ a.factorial) (ht : ¬p^(t+1) ∣ (D-1).factorial) :
    ∃ r : ℕ, r < D ∧ r < n ∧ p^e ∣ n-r := by
  have ht' : ¬p^(t+1) ∣ (d-1).factorial :=
    fun hh => ht (hh.trans (Nat.factorial_dvd_factorial (Nat.sub_le_sub_right hd 1)))
  obtain ⟨r, hr, hrp⟩ := h.residue p e t hp (hv.trans (h.lowDvd ha)) ht'
  exact ⟨r, hr.trans_le hd, hr.trans_le ((Nat.le_add_left _ _).trans h.hnm), hrp⟩

theorem pow_div_dvd_factorial (m p : ℕ) (hp : p.Prime) : p^(m / p) ∣ m.factorial := by
  refine dvd_trans ?_ (Nat.factorial_dvd_factorial (Nat.mul_div_le m p))
  rw [hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _),
    Nat.factorization_factorial_mul hp]
  exact Nat.le_add_left _ _

/-- Product of all primes up to 127. Only divisibility by those primes is needed. -/
def primorial127 : ℕ := 4014476939333036189094441199026045136645885247730

private theorem prime_dvd_primorial127 {p : ℕ} (hp : p.Prime) (h : p < 128) :
    p ∣ primorial127 := by
  have cert : ∀ i : Fin 128, i.val + 1 ∣ primorial127 ^ 7 := by decide +kernel
  have h0 := hp.pos
  have hh := cert ⟨p-1, by omega⟩
  change p - 1 + 1 ∣ primorial127 ^ 7 at hh
  rw [Nat.sub_add_cancel h0] at hh
  exact hp.dvd_of_dvd_pow hh

theorem Case.smooth127 {n d m : ℕ} {l : List ℕ} (h : Case n d m l) (hm : m < 128)
    {r b : ℕ} (hr : r < d) (hn : n < 2^b) : (n-r) ∣ primorial127 ^ b := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr ?_
  intro p k hp hpk
  rcases k with _ | k
  · simp
  have hdiv : n-r ∣ block n d := dvd_prod_of_mem (fun i => n-i) (mem_range.mpr hr)
  have hpm := h.le_of_prime_dvd hp ((dvd_pow_self p (Nat.succ_ne_zero k)).trans
    (hpk.trans hdiv))
  have hpr := prime_dvd_primorial127 hp (hpm.trans_lt hm)
  have hnd := h.hnm
  have hkb : 2^(k+1) < 2^b := lt_of_le_of_lt
      ((Nat.pow_le_pow_left hp.two_le _).trans (Nat.le_of_dvd (by omega) hpk))
      ((Nat.sub_le n r).trans_lt hn)
  have hle : k+1 ≤ b := ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hkb).le
  exact (pow_dvd_pow p hle).trans (pow_dvd_pow_of_dvd hpr _)

end Hickerson
