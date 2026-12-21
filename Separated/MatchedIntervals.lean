module

public import Separated.FactorialComparison
public import Mathlib.NumberTheory.Bertrand

@[expose] public section

/-! # Cancellation preserving both argument multisets

A matched pair (x,y) records a left occurrence x! and a right
occurrence y!. Cancelling leaves the integers in [y+1,x]. -/

open Finset
namespace Separated

def intervalProduct (a b : ℕ) : ℕ := ∏ i ∈ Icc a b, i

def intervalOf (t : ℕ × ℕ) : Finset ℕ := Icc (t.2 + 1) t.1

def blockOf (t : ℕ × ℕ) : ℕ := intervalProduct (t.2 + 1) t.1

/-- The maximum and minimum are attained. The chosen prime is the
greatest prime at most m. The left and right maps preserve multiplicity. -/
structure Matching (s : Sides) (n m p : ℕ)
    (bs : Multiset (ℕ × ℕ)) (us : Multiset ℕ) : Prop where
  min_left : n ∈ s.1
  max_left : m ∈ s.1
  left_bounds : ∀ x ∈ s.1, n ≤ x ∧ x ≤ m
  four : 4 ≤ n
  prime : p.Prime
  below : p ≤ m
  greatest : ∀ r : ℕ, r.Prime → r ≤ m → r ≤ p
  half : m < 2 * p
  gap : p + 2 ≤ n
  left : bs.map Prod.fst = s.1
  right : bs.map Prod.snd + us = s.2
  bounds : ∀ t ∈ bs, p ≤ t.2 ∧ t.2 + 2 ≤ n ∧ n ≤ t.1 ∧ t.1 ≤ m
  residual : ∀ u ∈ us, 2 ≤ u ∧ u < p
  eq : (bs.map blockOf).prod = facProd us

theorem interval_factorial {y x : ℕ} (h : y ≤ x) :
    y.factorial * intervalProduct (y+1) x = x.factorial := by
  unfold intervalProduct
  induction x, h using Nat.le_induction with
  | base => simp
  | succ x h ih =>
    have he : Icc (y+1) (x+1) = insert (x+1) (Icc (y+1) x) := by
      ext z
      simp only [mem_Icc, mem_insert]
      omega
    rw [he, prod_insert (by simp), Nat.mul_left_comm, ih, Nat.factorial_succ]

private theorem product_split (bs : Multiset (ℕ × ℕ))
    (h : ∀ t ∈ bs, t.2 ≤ t.1) :
    facProd (bs.map Prod.fst) = facProd (bs.map Prod.snd) * (bs.map blockOf).prod := by
  induction bs using Multiset.induction_on with
  | empty => simp [facProd]
  | cons b bs ih =>
    have hb : b.2.factorial * blockOf b = b.1.factorial :=
      interval_factorial (h b (Multiset.mem_cons_self ..))
    have hr := ih fun t ht => h t (Multiset.mem_cons_of_mem ht)
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, facProd_cons, facProd_cons,
      Multiset.prod_cons, hr, ← hb]
    ac_rfl

/-- A finite nonempty multiset has a largest member. -/
theorem maximum_member (s : Multiset ℕ) (hs : s ≠ 0) :
    ∃ m ∈ s, ∀ x ∈ s, x ≤ m := by
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hs
  have hne : s.toFinset.Nonempty := ⟨x, Multiset.mem_toFinset.mpr hx⟩
  exact ⟨s.toFinset.max' hne, Multiset.mem_toFinset.mp (s.toFinset.max'_mem hne),
    fun y hy => s.toFinset.le_max' y (Multiset.mem_toFinset.mpr hy)⟩

private theorem order_one {p u : ℕ} (hp : p.Prime) (hu : p ≤ u)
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

private theorem order_cons (p x : ℕ) (s : Multiset ℕ) :
    (facProd (x ::ₘ s)).factorization p =
      x.factorial.factorization p + (facProd s).factorization p := by
  rw [facProd_cons, Nat.factorization_mul (Nat.factorial_ne_zero x) (facProd_pos s).ne',
    Finsupp.add_apply]

private theorem order_card {p : ℕ} (hp : p.Prime) (xs : Multiset ℕ)
    (hl : ∀ x ∈ xs, p ≤ x ∧ x < 2 * p) :
    (facProd xs).factorization p = xs.card := by
  induction xs using Multiset.induction_on with
  | empty => simp [facProd]
  | cons x xs ih =>
    obtain ⟨h₁, h₂⟩ := hl x (Multiset.mem_cons_self ..)
    rw [order_cons, order_one hp h₁ h₂,
      ih (fun y hy => hl y (Multiset.mem_cons_of_mem hy)), Multiset.card_cons, Nat.add_comm]

/-- The remaining order at p counts the left arguments still to match. -/
private theorem pair_by_order {p : ℕ} (hp : p.Prime) (xs ys : Multiset ℕ)
    (hr : ∀ y ∈ ys, y < 2 * p)
    (hc : xs.card = (facProd ys).factorization p) :
    ∃ (bs : Multiset (ℕ × ℕ)) (us : Multiset ℕ),
      bs.map Prod.fst = xs ∧ bs.map Prod.snd + us = ys ∧
      (∀ t ∈ bs, p ≤ t.2) ∧ (∀ y ∈ us, y < p) := by
  induction ys using Multiset.induction_on generalizing xs with
  | empty =>
    have h₀ : xs = 0 := Multiset.card_eq_zero.mp (by simpa [facProd] using hc)
    exact ⟨0, 0, by simp [h₀]⟩
  | cons y ys ih =>
    have hr' : ∀ z ∈ ys, z < 2 * p := fun z hz => hr z (Multiset.mem_cons_of_mem hz)
    rw [order_cons] at hc
    by_cases hy : p ≤ y
    · rw [order_one hp hy (hr y (Multiset.mem_cons_self ..))] at hc
      have hne : xs ≠ 0 := Multiset.card_pos.mp (by omega)
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
      obtain ⟨zs, hzs⟩ := Multiset.exists_cons_of_mem hx
      rw [hzs, Multiset.card_cons] at hc
      obtain ⟨bs, us, hl, hright, hb, hu⟩ := ih zs hr' (by omega)
      refine ⟨(x,y) ::ₘ bs, us, ?_, ?_, ?_, hu⟩
      · simp [hl, hzs]
      · simp [hright]
      · intro t ht
        rcases Multiset.mem_cons.mp ht with rfl | ht
        · exact hy
        · exact hb t ht
    · rw [Nat.factorization_factorial_eq_zero_of_lt (lt_of_not_ge hy), zero_add] at hc
      obtain ⟨bs, us, hl, hright, hb, hu⟩ := ih xs hr' hc
      refine ⟨bs, y ::ₘ us, hl, ?_, hb, ?_⟩
      · simp [hright]
      · intro t ht
        rcases Multiset.mem_cons.mp ht with rfl | ht
        · exact lt_of_not_ge hy
        · exact hu t ht

theorem matched_intervals (s : Sides) (h : IsIdentity s) :
    ∃ n m p bs us, Matching s n m p bs us := by
  have hne := Multiset.exists_mem_of_ne_zero h.left
  let n := Nat.find hne
  have hn : n ∈ s.1 := Nat.find_spec hne
  have hmin : ∀ x ∈ s.1, n ≤ x := fun _ hx => Nat.find_min' hne hx
  obtain ⟨m, hm, hmax⟩ := maximum_member _ h.left
  have hnm := hmin m hm
  have hn₄ : 4 ≤ n := by
    obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero h.right
    have := h.gap n hn y hy
    have := h.low y hy
    omega
  obtain ⟨r, hr, h₁, h₂⟩ := Nat.exists_prime_lt_and_le_two_mul (m/2) (by omega)
  have hrm : r ≤ m := by omega
  let p := Nat.findGreatest Nat.Prime m
  have hp : Nat.Prime p := Nat.findGreatest_spec hrm hr
  have hpm : p ≤ m := Nat.findGreatest_le m
  have hgreat : ∀ q : ℕ, q.Prime → q ≤ m → q ≤ p :=
    fun _ hq hqm => Nat.le_findGreatest hqm hq
  have hhalf : m < 2 * p := by have := hgreat r hr hrm; omega
  have hpr : p ∣ facProd s.2 := by
    rw [← h.eq]
    exact (hp.dvd_factorial.mpr hpm).trans
      (Multiset.dvd_prod (Multiset.mem_map_of_mem Nat.factorial hm))
  obtain ⟨u, hu, hpu⟩ := hp.prime.exists_mem_multiset_map_dvd
    (s := s.2) (f := Nat.factorial) hpr
  have hgap : p + 2 ≤ n := by
    have := hp.dvd_factorial.mp hpu
    have := h.gap n hn u hu
    omega
  have hcount : s.1.card = (facProd s.2).factorization p := by
    rw [← h.eq]
    apply (order_card hp s.1 ?_).symm
    intro x hx
    have := hmin x hx
    have := hmax x hx
    omega
  have hsmall : ∀ y ∈ s.2, y < 2 * p := fun y hy => by
    have := h.gap n hn y hy
    omega
  obtain ⟨bs, us, hL, hR, hbs, hus⟩ := pair_by_order hp s.1 s.2 hsmall hcount
  have bounds (t : ℕ × ℕ) (ht : t ∈ bs) :
      p ≤ t.2 ∧ t.2 + 2 ≤ n ∧ n ≤ t.1 ∧ t.1 ≤ m := by
    have hl : t.1 ∈ s.1 := by rw [← hL]; exact Multiset.mem_map_of_mem _ ht
    have hr : t.2 ∈ s.2 := by
      rw [← hR]
      exact Multiset.mem_add.mpr (.inl (Multiset.mem_map_of_mem _ ht))
    exact ⟨hbs t ht, h.gap n hn t.2 hr, hmin _ hl, hmax _ hl⟩
  refine ⟨n, m, p, bs, us, hn, hm, fun x hx => ⟨hmin x hx, hmax x hx⟩, hn₄,
    hp, hpm, hgreat, hhalf, hgap, hL, hR, bounds, ?_, ?_⟩
  · intro y hy
    have hmem : y ∈ s.2 := by rw [← hR]; exact Multiset.mem_add.mpr (.inr hy)
    exact ⟨h.low y hmem, hus y hy⟩
  · have hsplit := product_split bs (fun t ht => by
      obtain ⟨_, hy, hx, _⟩ := bounds t ht
      omega)
    apply Nat.eq_of_mul_eq_mul_left (facProd_pos (bs.map Prod.snd))
    rw [← hsplit, hL, h.eq, ← hR]
    simp [facProd]

end Separated
