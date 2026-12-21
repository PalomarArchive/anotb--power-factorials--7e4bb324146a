module

public import Separated.MatchedIntervals

@[expose] public section

/-! # The union interval for two separated lists of factorials

Two different blocks may furnish the endpoints of the union. Every
block contains n−1 and n. The union product divides the product of the
blocks, and each block divides the union product. -/

open Finset
namespace Separated

/-- Necessary conditions on the four numerical parameters alone. -/
structure UnionData (s : Sides) (n m a R : ℕ) : Prop where
  min_left : n ∈ s.1
  max_left : m ∈ s.1
  left_bounds : ∀ x ∈ s.1, n ≤ x ∧ x ≤ m
  four : 4 ≤ n
  half : m < 2 * a
  start : a ≤ n - 1
  residual : 2 ≤ R ∧ R < a
  composite : ∀ k ∈ Icc a m, 2 ≤ k ∧ ¬ k.Prime
  support : ∀ r : ℕ, r.Prime → (r ∣ intervalProduct a m ↔ r ≤ R)
  factorial : ∀ q : ℕ, q.Prime → q ∣ n * (n-1) → q.factorial ∣ intervalProduct a m

/-- A matching realizes the union with its exact endpoints. A pair (x,y)
has block [y+1,x]. The original left arguments are the first coordinates,
and the original right arguments are the second coordinates together with us. -/
structure CoveredMatching (s : Sides) (n m a R p : ℕ)
    (bs : Multiset (ℕ × ℕ)) (us : Multiset ℕ) : Prop extends Matching s n m p bs us where
  nonempty : bs ≠ 0
  multiplicity : bs.card = s.1.card
  max_residual : R ∈ us
  residual_bound : ∀ u ∈ us, u ≤ R
  prime_before : p < a
  reaches_start : ∃ b ∈ bs, b.2 + 1 = a
  reaches_min : ∃ b ∈ bs, b.1 = n
  reaches_max : ∃ b ∈ bs, b.1 = m
  common : ∀ b ∈ bs, n-1 ∈ intervalOf b ∧ n ∈ intervalOf b
  subset : ∀ b ∈ bs, intervalOf b ⊆ Icc a m
  covers : ∀ k ∈ Icc a m, ∃ b ∈ bs, k ∈ intervalOf b
  block_dvd : ∀ b ∈ bs, blockOf b ∣ intervalProduct a m
  union_dvd : intervalProduct a m ∣ (bs.map blockOf).prod

private theorem interval_split {a x m : ℕ} (ha : a ≤ x) (hm : x ≤ m) :
    intervalProduct a m = intervalProduct a x * intervalProduct (x+1) m := by
  have he : Icc a m = Icc a x ∪ Icc (x+1) m := by
    ext k
    simp only [mem_union, mem_Icc]
    omega
  have hd : Disjoint (Icc a x) (Icc (x+1) m) := by
    rw [Finset.disjoint_left]
    intro k h₁ h₂
    rw [mem_Icc] at h₁ h₂
    omega
  unfold intervalProduct
  rw [he, Finset.prod_union hd]

private theorem member_dvd_block {t : ℕ × ℕ} {k : ℕ} (hk : k ∈ intervalOf t) :
    k ∣ blockOf t := Finset.dvd_prod_of_mem (fun i => i) hk

private theorem block_dvd_union {t : ℕ × ℕ} {a m : ℕ} (hb : intervalOf t ⊆ Icc a m) :
    blockOf t ∣ intervalProduct a m :=
  Finset.prod_dvd_prod_of_subset _ _ (fun i => i) hb

/-- The leftmost block supplies the start of the union. If it stops short
of m, a distinct block ending at m supplies the remaining entries. -/
private theorem interval_dvd_product {bs : Multiset (ℕ × ℕ)} {a n m : ℕ}
    {b c : ℕ × ℕ} (hb : b ∈ bs) (hc : c ∈ bs)
    (ha : b.2 + 1 = a) (hm : c.1 = m)
    (hb' : n ∈ intervalOf b) (hc' : n ∈ intervalOf c) (hbm : b.1 ≤ m) :
    intervalProduct a m ∣ (bs.map blockOf).prod := by
  obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hb'
  obtain ⟨lo', _⟩ := Finset.mem_Icc.mp hc'
  have hfirst : intervalProduct a b.1 = blockOf b := by rw [← ha]; rfl
  by_cases h : b.1 = m
  · have hd := Multiset.dvd_prod (Multiset.mem_map_of_mem blockOf hb)
    rwa [← hfirst, h] at hd
  have hne : c ≠ b := by intro he; rw [he] at hm; contradiction
  obtain ⟨rest, he⟩ := Multiset.exists_cons_of_mem hb
  have hcr : c ∈ rest := by
    rw [he] at hc
    exact (Multiset.mem_cons.mp hc).resolve_left hne
  have hsub : Icc (b.1+1) m ⊆ intervalOf c :=
    Finset.Icc_subset_Icc (by omega) hm.ge
  have hd : intervalProduct (b.1+1) m ∣ blockOf c :=
    Finset.prod_dvd_prod_of_subset _ _ (fun i => i) hsub
  rw [interval_split (by omega : a ≤ b.1) hbm, hfirst, he, Multiset.map_cons, Multiset.prod_cons]
  exact mul_dvd_mul_left _ (hd.trans (Multiset.dvd_prod (Multiset.mem_map_of_mem _ hcr)))

variable {s : Sides} {n m a R p : ℕ} {bs : Multiset (ℕ × ℕ)} {us : Multiset ℕ}

private theorem right_endpoint (h : Matching s n m p bs us)
    {x : ℕ} (hx : x ∈ s.1) : ∃ b ∈ bs, b.1 = x := by
  rw [← h.left] at hx
  exact Multiset.mem_map.mp hx

private theorem common_members (h : Matching s n m p bs us) (b : ℕ × ℕ) (hb : b ∈ bs) :
    n-1 ∈ intervalOf b ∧ n ∈ intervalOf b := by
  obtain ⟨_, h₁, h₂, _⟩ := h.bounds b hb
  simp only [intervalOf, mem_Icc]
  omega

theorem Matching.covered (h : Matching s n m p bs us) :
    ∃ a R, CoveredMatching s n m a R p bs us := by
  obtain ⟨b, hb, hbn⟩ := right_endpoint h h.min_left
  obtain ⟨c, hc, hcm⟩ := right_endpoint h h.max_left
  have hbs : bs ≠ 0 := fun hz => by rw [hz] at hb; exact Multiset.notMem_zero _ hb
  have hx : n ∣ (bs.map blockOf).prod :=
    (member_dvd_block (common_members h b hb).2).trans
      (Multiset.dvd_prod (Multiset.mem_map_of_mem _ hb))
  have hus : us ≠ 0 := by
    intro hz
    rw [h.eq, hz, show facProd 0 = 1 by simp [facProd], Nat.dvd_one] at hx
    have := h.four
    omega
  obtain ⟨R, hR, hRmax⟩ := maximum_member us hus
  have hne : ∃ y, y ∈ bs.map Prod.snd := ⟨b.2, Multiset.mem_map_of_mem _ hb⟩
  let a := Nat.find hne + 1
  obtain ⟨d, hd, hd'⟩ := Multiset.mem_map.mp (Nat.find_spec hne)
  have hda : d.2 + 1 = a := congrArg (· + 1) hd'
  have hlow (t : ℕ × ℕ) (ht : t ∈ bs) : a ≤ t.2 + 1 :=
    Nat.succ_le_succ (Nat.find_min' hne (Multiset.mem_map_of_mem _ ht))
  have hsub (t : ℕ × ℕ) (ht : t ∈ bs) : intervalOf t ⊆ Icc a m :=
    Finset.Icc_subset_Icc (hlow t ht) (h.bounds t ht).2.2.2
  have hdmem := (common_members h d hd).2
  have hcmem := (common_members h c hc).2
  have hpm : p < a := by rw [← hda]; exact Nat.lt_succ_of_le (h.bounds d hd).1
  have hcount : bs.card = s.1.card := by rw [← h.left, Multiset.card_map]
  refine ⟨a, R, h, hbs, hcount, hR, hRmax, hpm, ⟨d, hd, hda⟩, ⟨b, hb, hbn⟩,
    ⟨c, hc, hcm⟩, common_members h, hsub, ?_, fun t ht => block_dvd_union (hsub t ht),
    interval_dvd_product hd hc hda hcm hdmem hcmem (h.bounds d hd).2.2.2⟩
  intro k hk
  obtain ⟨ha, hm⟩ := mem_Icc.mp hk
  by_cases hkn : k ≤ n
  · exact ⟨d, hd, mem_Icc.mpr ⟨hda.le.trans ha, hkn.trans (mem_Icc.mp hdmem).2⟩⟩
  · exact ⟨c, hc, mem_Icc.mpr
      ⟨(mem_Icc.mp hcmem).1.trans (le_of_not_ge hkn), hm.trans hcm.ge⟩⟩

theorem CoveredMatching.unionData (h : CoveredMatching s n m a R p bs us) :
    UnionData s n m a R := by
  have ha := h.prime_before
  have hr := h.residual R h.max_residual
  have ha₂ : 2 ≤ a := h.prime.two_le.trans ha.le
  obtain ⟨b, hb, hba⟩ := h.reaches_start
  have hstart : a ≤ n-1 := by
    rw [← hba]
    exact (mem_Icc.mp (h.common b hb).1).1
  have hhalf := h.half
  refine ⟨h.min_left, h.max_left, h.left_bounds, h.four, by omega, hstart,
    ⟨hr.1, hr.2.trans ha⟩, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp hk
    exact ⟨ha₂.trans h₁, fun hk' => (ha.trans_le h₁).not_ge (h.greatest k hk' h₂)⟩
  · intro r hprime
    constructor
    · intro hd
      have htot := hd.trans h.union_dvd
      rw [h.eq] at htot
      obtain ⟨u, hu, hru⟩ := hprime.prime.exists_mem_multiset_map_dvd
        (s := us) (f := Nat.factorial) htot
      exact (hprime.dvd_factorial.mp hru).trans (h.residual_bound u hu)
    · intro hle
      have hd : r ∣ facProd us := (hprime.dvd_factorial.mpr hle).trans
        (Multiset.dvd_prod (Multiset.mem_map_of_mem _ h.max_residual))
      rw [← h.eq] at hd
      obtain ⟨t, ht, hrt⟩ := hprime.prime.exists_mem_multiset_map_dvd hd
      exact hrt.trans (h.block_dvd t ht)
  · intro q hq hdiv
    refine common_factorial_dvd hq h.nonempty h.eq ?_ h.block_dvd
    intro t ht
    rcases hq.dvd_mul.mp hdiv with hn | hn
    · exact hn.trans (member_dvd_block (h.common t ht).2)
    · exact hn.trans (member_dvd_block (h.common t ht).1)

/-- Mixed lists reduce to the numerical union conditions and an exact
decomposition that retains the multiplicity of each original argument. -/
theorem mixed_reduction (s : Sides) (h : IsIdentity s) :
    ∃ n m a R, UnionData s n m a R ∧ ∃ p bs us, CoveredMatching s n m a R p bs us := by
  obtain ⟨n, m, p, bs, us, hmatch⟩ := matched_intervals s h
  obtain ⟨a, R, hc⟩ := hmatch.covered
  exact ⟨n, m, a, R, hc.unionData, p, bs, us, hc⟩

/-- A direct statement in terms of ordinary interval products. -/
theorem union_condition (s : Sides) (h : IsIdentity s) :
    ∃ n m a R : ℕ,
      n ∈ s.1 ∧ m ∈ s.1 ∧ (∀ x ∈ s.1, n ≤ x ∧ x ≤ m) ∧
      4 ≤ n ∧ m < 2 * a ∧ a ≤ n-1 ∧ 2 ≤ R ∧ R < a ∧
      (∀ k ∈ Icc a m, 2 ≤ k ∧ ¬k.Prime) ∧
      (∀ r : ℕ, r.Prime → (r ∣ ∏ k ∈ Icc a m, k ↔ r ≤ R)) ∧
      (∀ q : ℕ, q.Prime → q ∣ n * (n-1) → q.factorial ∣ ∏ k ∈ Icc a m, k) := by
  obtain ⟨n, m, a, R, hu, _⟩ := mixed_reduction s h
  exact ⟨n, m, a, R, hu.min_left, hu.max_left, hu.left_bounds, hu.four, hu.half,
    hu.start, hu.residual.1, hu.residual.2, hu.composite, hu.support, hu.factorial⟩

/-! ## Compatibility with descending blocks and Separated.Product -/

theorem interval_as_block {y x : ℕ} (h : y ≤ x) :
    intervalProduct (y+1) x = Hickerson.block x (x-y) := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos y)
  rw [interval_factorial h]
  have hf := Nat.factorial_mul_descFactorial (Nat.sub_le x y)
  rw [show x - (x-y) = y by omega, Nat.descFactorial_eq_prod_range] at hf
  exact hf.symm

/-- The union is itself an admissible descending block, even when
it is strictly larger than each of the matched blocks. -/
theorem CoveredMatching.union_as_block (h : CoveredMatching s n m a R p bs us) :
    Span n m (m-a+1) ∧ intervalProduct a m = Hickerson.block m (m-a+1) := by
  have hnm := (h.left_bounds m h.max_left).1
  have hgap := h.gap
  have hhalf := h.half
  have hpa := h.prime_before
  have ha := h.unionData.start
  have h4 := h.four
  refine ⟨⟨hnm, by omega, by omega, by omega, by omega⟩, ?_⟩
  have he := interval_as_block (by omega : a-1 ≤ m)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ a), show m - (a-1) = m-a+1 by omega] at he

/-- Convert a matched pair (x,y) to the endpoint and length (x,x−y). -/
def endLength (t : ℕ × ℕ) : ℕ × ℕ := (t.1, t.1-t.2)

theorem CoveredMatching.toProduct (h : CoveredMatching s n m a R p bs us) :
    Product n (bs.toList.map endLength) us.toList := by
  have hgap := h.gap
  have hhalf := h.half
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using h.nonempty
  · intro t ht
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h.bounds b (Multiset.mem_toList.mp hb)
    change Span n b.1 (b.1 - b.2)
    exact ⟨h₃, by omega, by omega, by omega, by omega⟩
  · intro u hu
    obtain ⟨h₂, hp⟩ := h.residual u (Multiset.mem_toList.mp hu)
    exact ⟨h₂, by omega⟩
  · have he : (bs.toList.map endLength).map val = bs.toList.map blockOf := by
      rw [List.map_map]
      apply List.map_congr_left
      intro t ht
      obtain ⟨_, h₂, h₃, _⟩ := h.bounds t (Multiset.mem_toList.mp ht)
      exact (interval_as_block (by omega : t.2 ≤ t.1)).symm
    rw [he, Multiset.prod_map_toList, Multiset.prod_map_toList]
    exact h.eq

end Separated
