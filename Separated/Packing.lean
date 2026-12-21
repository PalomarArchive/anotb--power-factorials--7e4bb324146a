module

public import Separated.Base
public import Mathlib.NumberTheory.Bertrand

@[expose] public section

/-! # Matching factorials across a common gap

A prime above half the maximum left index occurs on the right. It therefore
occurs exactly once in every left factorial. Match each right factorial
containing the prime to the next unused left factorial, keeping both the
endpoint and the length of the resulting block.
-/

noncomputable section
open Finset Hickerson Power373
namespace Separated

variable {n : ℕ}

private theorem factorial_order_one {p u : ℕ} (hp : p.Prime) (hu : p ≤ u)
    (ht : u < 2 * p) : u.factorial.factorization p = 1 := by
  have hsq : u < p ^ 2 := by
    rw [sq]
    exact ht.trans_le (Nat.mul_le_mul_right p hp.two_le)
  have hlog := Nat.log_lt_of_lt_pow' (by decide : (2 : ℕ) ≠ 0) hsq
  rw [Nat.factorization_factorial hp hlog, show Ico 1 2 = ({1} : Finset ℕ) by decide,
    sum_singleton, pow_one]
  have h₁ : 1 ≤ u / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa using hu)
  have h₂ : u / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr ht
  omega

private theorem map_prod_ne {α : Type*} {f : α → ℕ} {l : List α}
    (h : ∀ a ∈ l, f a ≠ 0) : (l.map f).prod ≠ 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons]
    exact mul_ne_zero (h a List.mem_cons_self)
      (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem factorial_order_cons (p u : ℕ) (xs : List ℕ) :
    ((u :: xs).map Nat.factorial).prod.factorization p =
      u.factorial.factorization p + (xs.map Nat.factorial).prod.factorization p := by
  rw [List.map_cons, List.prod_cons, Nat.factorization_mul (Nat.factorial_ne_zero u)
    (map_prod_ne fun x _ => Nat.factorial_ne_zero x), Finsupp.add_apply]

private theorem factorial_order_left {p : ℕ} (hp : p.Prime) (xs : List ℕ)
    (hl : ∀ x ∈ xs, p ≤ x ∧ x < 2*p) :
    (xs.map Nat.factorial).prod.factorization p = xs.length := by
  induction xs with
  | nil => simp
  | cons k xs ih =>
    obtain ⟨h₁, h₂⟩ := hl k List.mem_cons_self
    rw [factorial_order_cons, factorial_order_one hp h₁ h₂,
      ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)), List.length_cons, Nat.add_comm]

/-- The number of left indices still to match is the remaining order at p.
The product identity is kept uncancelled throughout the induction. -/
private theorem match_factors {p : ℕ} (hp : p.Prime) (hpn : p ≤ n) (hnp : n < 2*p)
    (xs ys : List ℕ) (hl : ∀ x ∈ xs, n ≤ x ∧ x < 2*p)
    (hr : ∀ y ∈ ys, 2 ≤ y ∧ y+2 ≤ n)
    (hlen : xs.length = (ys.map Nat.factorial).prod.factorization p) :
    ∃ (ds : List (ℕ × ℕ)) (us : List ℕ),
      ds.length = xs.length ∧
      (∀ t ∈ ds, Span n t.1 t.2) ∧
      (∀ u ∈ us, 2 ≤ u ∧ u+2 ≤ n) ∧
      (ys.map Nat.factorial).prod * (ds.map val).prod =
        (xs.map Nat.factorial).prod * (us.map Nat.factorial).prod := by
  induction ys generalizing xs with
  | nil =>
    simp at hlen
    subst xs
    exact ⟨[], [], by simp⟩
  | cons y ys ih =>
    obtain ⟨hy, hyn⟩ := hr y List.mem_cons_self
    have hr' := fun u hu => hr u (List.mem_cons_of_mem _ hu)
    rw [factorial_order_cons] at hlen
    by_cases hpy : p ≤ y
    · rw [factorial_order_one hp hpy (by omega)] at hlen
      cases xs with
      | nil => rw [List.length_nil] at hlen; omega
      | cons k xs =>
        obtain ⟨hnk, hkp⟩ := hl k List.mem_cons_self
        rw [List.length_cons] at hlen
        obtain ⟨ds, us, hds, hd, hu, heq⟩ :=
          ih xs (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hr' (by omega)
        refine ⟨(k, k-y) :: ds, us, by simp [hds], ?_, hu, ?_⟩
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact ⟨hnk, hkp.trans_le (Nat.mul_le_mul_left 2 hpn), by omega, by omega, by omega⟩
          · exact hd t ht
        · have hfac := Nat.factorial_mul_descFactorial (Nat.sub_le k y)
          rw [show k - (k-y) = y by omega, Nat.descFactorial_eq_prod_range] at hfac
          change y.factorial * val (k, k-y) = k.factorial at hfac
          simp only [List.map_cons, List.prod_cons]
          calc
            _ = (y.factorial * val (k, k-y)) *
                ((ys.map Nat.factorial).prod * (ds.map val).prod) := by ac_rfl
            _ = _ := by rw [hfac, heq, Nat.mul_assoc]
    · rw [Nat.factorization_factorial_eq_zero_of_lt (lt_of_not_ge hpy), zero_add] at hlen
      obtain ⟨ds, us, hds, hd, hu, heq⟩ := ih xs hl hr' hlen
      refine ⟨ds, y :: us, hds, hd, ?_, ?_⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact ⟨hy, hyn⟩
        · exact hu t ht
      · simp only [List.map_cons, List.prod_cons]
        rw [Nat.mul_assoc, heq]
        ac_rfl

theorem pack {xs ys : List ℕ} (hn : 4 ≤ n) (hne : xs ≠ [])
    (hl : ∀ x ∈ xs, n ≤ x) (hr : ∀ y ∈ ys, 2 ≤ y ∧ y+2 ≤ n)
    (eq : (xs.map Nat.factorial).prod = (ys.map Nat.factorial).prod) :
    ∃ ds us, Product n ds us := by
  let k := xs.max hne
  have hk : k ∈ xs := List.max_mem hne
  have hnk := hl k hk
  obtain ⟨p, hp, hp₁, hp₂⟩ := Nat.exists_prime_lt_and_le_two_mul (k/2) (by omega)
  have hpR : p ∣ (ys.map Nat.factorial).prod := by
    rw [← eq]
    exact (hp.dvd_factorial.mpr (show p ≤ k by omega)).trans
      (List.dvd_prod (List.mem_map_of_mem hk))
  obtain ⟨y, hy, hpy⟩ :=
    hp.prime.exists_mem_multiset_map_dvd (s := (ys : Multiset ℕ)) (f := Nat.factorial) hpR
  have hpn : p ≤ n :=
    (hp.dvd_factorial.mp hpy).trans ((Nat.le_add_right y 2).trans (hr y hy).2)
  have hleft (x : ℕ) (hx : x ∈ xs) : n ≤ x ∧ x < 2*p :=
    ⟨hl x hx, (show x ≤ k from List.le_max_of_mem hx).trans_lt (by omega)⟩
  have hlen : xs.length = (ys.map Nat.factorial).prod.factorization p := by
    rw [← eq]
    exact (factorial_order_left hp xs fun x hx =>
      ⟨hpn.trans (hl x hx), (hleft x hx).2⟩).symm
  obtain ⟨ds, us, hds, hd, hu, heq⟩ :=
    match_factors hp hpn (by omega) xs ys hleft hr hlen
  refine ⟨ds, us, ⟨?_, hd, hu, ?_⟩⟩
  · intro h
    rw [h, List.length_nil] at hds
    exact hne (List.length_eq_zero_iff.mp hds.symm)
  · rw [← eq] at heq
    exact Nat.eq_of_mul_eq_mul_left
      (Nat.pos_of_ne_zero (map_prod_ne fun x _ => Nat.factorial_ne_zero x)) heq

/-! ## Equality cases for additive functions on the two products -/

private theorem nonneg_product {α : Type*} {F : ℕ → ℝ} (ha : IsAdd F)
    {f : α → ℕ} {l : List α} (hne : ∀ x ∈ l, f x ≠ 0)
    (hf : ∀ x ∈ l, 0 ≤ F (f x)) :
    0 ≤ F (l.map f).prod ∧ (F (l.map f).prod = 0 → ∀ x ∈ l, F (f x) = 0) := by
  induction l with
  | nil =>
    have h := ha 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at h
    have hz : F 1 = 0 := by linarith
    simp [hz]
  | cons a l ih =>
    have hne' : ∀ x ∈ l, f x ≠ 0 := fun x hx => hne x (List.mem_cons_of_mem _ hx)
    obtain ⟨hpos, hzero⟩ := ih hne' fun x hx => hf x (List.mem_cons_of_mem _ hx)
    have ha' := hf a List.mem_cons_self
    rw [List.map_cons, List.prod_cons, ha _ _ (hne a List.mem_cons_self) (map_prod_ne hne')]
    refine ⟨add_nonneg ha' hpos, ?_⟩
    intro hz x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · linarith
    · exact hzero (by linarith) x hx

private theorem vanish {ds us} (rep : Product n ds us) {F : ℕ → ℝ}
    (ha : IsAdd F) (hb : ∀ t ∈ ds, F (val t) ≤ 0)
    (hf : ∀ u ∈ us, 0 ≤ F u.factorial) :
    (∀ t ∈ ds, F (val t) = 0) ∧ (∀ u ∈ us, F u.factorial = 0) := by
  have hneg : IsAdd (fun a => -F a) := by
    intro a b ha' hb'
    change -F (a * b) = -F a + -F b
    rw [ha a b ha' hb', neg_add]
  have hne : ∀ t ∈ ds, val t ≠ 0 := by
    intro t ht
    have := (rep.spans t ht).length
    exact Hickerson.Transfer.block_ne (n := t.1) (d := t.2) (by omega)
  obtain ⟨hleft, hds⟩ := nonneg_product hneg hne (fun t ht => neg_nonneg.mpr (hb t ht))
  obtain ⟨hright, hus⟩ := nonneg_product ha (fun u _ => Nat.factorial_ne_zero u) hf
  have hz : F (ds.map val).prod = 0 :=
    le_antisymm (neg_nonneg.mp hleft) (by rw [rep.eq]; exact hright)
  exact ⟨fun t ht => neg_eq_zero.mp (hds (neg_eq_zero.mpr hz) t ht),
    hus (by rw [← rep.eq]; exact hz)⟩

theorem limits {ds us} (rep : Product n ds us) {j M : ℕ} {G : ℕ → ℝ}
    (sep : Separation n j M G) :
    (∀ t ∈ ds, t.2 < j) ∧ (∀ u ∈ us, u < M) := by
  obtain ⟨hd, hu⟩ := vanish rep sep.add
    (fun t h => sep.blk t.1 t.2 (rep.spans t h))
    (fun u h => sep.fac u (rep.bounds u h).1 (rep.bounds u h).2)
  constructor
  · intro t h
    exact lt_of_not_ge fun hj => (sep.blkNeg t.1 t.2 (rep.spans t h) hj).ne (hd t h)
  · intro u h
    obtain ⟨h₂, hn⟩ := rep.bounds u h
    exact lt_of_not_ge fun hM => (sep.facPos u h₂ hn hM).ne (hu u h).symm

theorem impossible {ds us} (rep : Product n ds us) {F : ℕ → ℝ}
    (ha : IsAdd F) (hb : ∀ t ∈ ds, F (val t) < 0)
    (hf : ∀ u ∈ us, 0 ≤ F u.factorial) : False := by
  obtain ⟨hd, _⟩ := vanish rep ha (fun t h => (hb t h).le) hf
  obtain ⟨t, ds', rfl⟩ := List.exists_cons_of_ne_nil rep.nonempty
  exact (hb t List.mem_cons_self).ne (hd t List.mem_cons_self)

end Separated
