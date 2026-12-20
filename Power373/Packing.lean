module

public import Power373.Base
public import Mathlib.NumberTheory.Bertrand

@[expose] public section

/-! # Matching all copies of the top factorial

A prime above half the top index counts the large factors with their
multiplicities. The matching uses only products, so no ordering of the
indices is needed.
-/

namespace Power373

open Finset Hickerson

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

private theorem map_prod_ne {f : ℕ → ℕ} {l : List ℕ} (h : ∀ a ∈ l, f a ≠ 0) :
    (l.map f).prod ≠ 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons]
    exact mul_ne_zero (h a List.mem_cons_self)
      (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- Replace each large index u by its complementary block of length n-u.
The power on the right counts exactly those replacements. -/
private theorem match_factors {p : ℕ} (hp : p.Prime) (hn : n < 2 * p) (l : List ℕ)
    (hl : ∀ u ∈ l, 2 ≤ u ∧ u + 2 ≤ n) :
    ∃ ds us : List ℕ,
      ds.length = (l.map Nat.factorial).prod.factorization p ∧
      (∀ d ∈ ds, 2 ≤ d ∧ 2*d ≤ n) ∧
      (∀ u ∈ us, 2 ≤ u ∧ u + 2 ≤ n) ∧
      (l.map Nat.factorial).prod * (ds.map (block n)).prod =
        n.factorial ^ ds.length * (us.map Nat.factorial).prod := by
  induction l with
  | nil => exact ⟨[], [], by simp⟩
  | cons a l ih =>
    obtain ⟨ha, han⟩ := hl a List.mem_cons_self
    obtain ⟨ds, us, hlen, hd, hu, heq⟩ :=
      ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hv : ((a :: l).map Nat.factorial).prod.factorization p =
        a.factorial.factorization p + (l.map Nat.factorial).prod.factorization p := by
      rw [List.map_cons, List.prod_cons, Nat.factorization_mul (Nat.factorial_ne_zero a)
        (map_prod_ne fun x _ => Nat.factorial_ne_zero x), Finsupp.add_apply]
    by_cases h : p ≤ a
    · refine ⟨(n-a) :: ds, us, ?_, ?_, hu, ?_⟩
      · rw [List.length_cons, hlen, hv, factorial_order_one hp h (by omega), Nat.add_comm]
      · intro d hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · omega
        · exact hd d hmem
      · have hfac := Nat.factorial_mul_descFactorial (Nat.sub_le n a)
        rw [show n - (n-a) = a by omega, Nat.descFactorial_eq_prod_range] at hfac
        change a.factorial * block n (n-a) = n.factorial at hfac
        rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
          List.length_cons, pow_succ']
        calc
          _ = (a.factorial * block n (n-a)) *
              ((l.map Nat.factorial).prod * (ds.map (block n)).prod) := by ac_rfl
          _ = _ := by rw [hfac, heq, Nat.mul_assoc]
    · refine ⟨ds, a :: us, ?_, hd, ?_, ?_⟩
      · rw [hv, Nat.factorization_factorial_eq_zero_of_lt (lt_of_not_ge h), zero_add, hlen]
      · intro u hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact ⟨ha, han⟩
        · exact hu u hmem
      · rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Nat.mul_assoc, heq]
        ac_rfl

theorem pack {e : ℕ} {l : List ℕ} (hn : 4 ≤ n) (he : 0 < e)
    (hl : ∀ u ∈ l, 2 ≤ u ∧ u + 2 ≤ n)
    (eq : (n.factorial)^e = (l.map Nat.factorial).prod) : ∃ ds us, Pack n ds us := by
  obtain ⟨p, hp, hp₁, hp₂⟩ := Nat.exists_prime_lt_and_le_two_mul (n/2) (by omega)
  have ht : n < 2 * p := by omega
  obtain ⟨ds, us, hlen, hd, hu, hprod⟩ := match_factors hp ht l hl
  have hc : ds.length = e := by
    rw [hlen, ← eq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      factorial_order_one hp (by omega : p ≤ n) ht, Nat.mul_one]
  refine ⟨ds, us, ⟨?_, hd, hu, ?_⟩⟩
  · intro h
    rw [h, List.length_nil] at hc
    omega
  · rw [← eq, hc] at hprod
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (Nat.factorial_pos n) e) hprod

/-! ## Equality cases for additive functions on products -/

private theorem nonneg_product {F : ℕ → ℝ} (ha : IsAdd F)
    {f : ℕ → ℕ} {l : List ℕ} (hne : ∀ x ∈ l, f x ≠ 0)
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

private theorem vanish {ds us : List ℕ} (rep : Pack n ds us) {F : ℕ → ℝ}
    (ha : IsAdd F) (hb : ∀ d ∈ ds, F (block n d) ≤ 0)
    (hf : ∀ u ∈ us, 0 ≤ F u.factorial) :
    (∀ d ∈ ds, F (block n d) = 0) ∧ (∀ u ∈ us, F u.factorial = 0) := by
  have hneg : IsAdd (fun a => -F a) := by
    intro a b ha' hb'
    change -F (a * b) = -F a + -F b
    rw [ha a b ha' hb', neg_add]
  have hne : ∀ d ∈ ds, block n d ≠ 0 := by
    intro d hd
    have := (rep.lengths d hd).2
    exact Hickerson.Transfer.block_ne (by omega)
  obtain ⟨hleft, hds⟩ := nonneg_product hneg hne (fun d hd => neg_nonneg.mpr (hb d hd))
  obtain ⟨hright, hus⟩ := nonneg_product ha (fun u _ => Nat.factorial_ne_zero u) hf
  have hz : F (ds.map (block n)).prod = 0 :=
    le_antisymm (neg_nonneg.mp hleft) (by rw [rep.eq]; exact hright)
  exact ⟨fun d hd => neg_eq_zero.mp (hds (neg_eq_zero.mpr hz) d hd),
    hus (by rw [← rep.eq]; exact hz)⟩

theorem limits {ds us : List ℕ} (rep : Pack n ds us) {j M : ℕ} {D : ℕ → ℝ}
    (sep : Sep n j M D) : (∀ d ∈ ds, d < j) ∧ (∀ u ∈ us, u < M) := by
  obtain ⟨hd, hu⟩ := vanish rep sep.add
    (fun d h => sep.blk d (rep.lengths d h).1 (rep.lengths d h).2)
    (fun u h => sep.fac u (rep.bounds u h).1 (rep.bounds u h).2)
  constructor
  · intro d h
    obtain ⟨h₂, hn⟩ := rep.lengths d h
    exact lt_of_not_ge fun hj => (sep.blkNeg d h₂ hn hj).ne (hd d h)
  · intro u h
    obtain ⟨h₂, hn⟩ := rep.bounds u h
    exact lt_of_not_ge fun hM => (sep.facPos u h₂ hn hM).ne (hu u h).symm

theorem impossible {ds us : List ℕ} (rep : Pack n ds us) {F : ℕ → ℝ}
    (ha : IsAdd F) (hb : ∀ d ∈ ds, F (block n d) < 0)
    (hf : ∀ u ∈ us, 0 ≤ F u.factorial) : False := by
  obtain ⟨hd, _⟩ := vanish rep ha (fun d h => (hb d h).le) hf
  obtain ⟨d, ds', rfl⟩ := List.exists_cons_of_ne_nil rep.nonempty
  exact (hb d List.mem_cons_self).ne (hd d List.mem_cons_self)

end Power373
