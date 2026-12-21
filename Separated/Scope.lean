module

public import Separated.Compatible
public import Separated.Formulas
public import Separated.SmallRange

@[expose] public section

/-! # The finite obstruction to the proposed five-identity list

The classification through 128 allows arbitrary multiplicities. The
remaining primitive pairs would be exactly the exceptions to the list. -/

noncomputable section
namespace Separated

private theorem bounded_formulas (s : Sides) (hs : Formulas s) : ∀ x ∈ s.1, x ≤ 128 := by
  intro x hx
  rcases ((formulas_iff s).mpr hs).2 with h | h
  · rcases h x hx with rfl | rfl <;> decide
  · rw [h x hx]
    decide

/-- The bound is on the largest left argument. Neither length is bounded. -/
theorem through_128 (s : Sides) :
    (IsIdentity s ∧ ∀ x ∈ s.1, x ≤ 128) ↔ Formulas s :=
  ⟨fun h => formulas s h.1 (small_range s h.1 h.2),
   fun h => ⟨((formulas_iff s).mpr h).1, bounded_formulas s h⟩⟩

theorem five_through_128 (s : Sides) :
    (Primitive s ∧ ∀ x ∈ s.1, x ≤ 128) ↔ s ∈ fiveFormulas := by
  constructor
  · exact fun h => (primitive_formulas_iff s).mp ⟨h.1, small_range s h.1.1 h.2⟩
  · intro h
    obtain ⟨hp,hx⟩ := (primitive_formulas_iff s).mpr h
    exact ⟨hp,bounded_formulas s (formulas s hp.1 hx)⟩

/-- The explicit logarithmic bound applies to every admissible cutoff. -/
theorem cutoff_bound (s : Sides) (h : IsIdentity s) (n : ℕ) (fit : Fits n s) :
    Real.log (Real.log n) < (10 : ℝ)^100 := by
  obtain ⟨y,hy⟩ := Multiset.exists_mem_of_ne_zero h.right
  have n4 := le_trans (Nat.add_le_add_right (h.low y hy) 2) (fit.2 y hy)
  by_contra! hbad
  apply exclude n n4 hbad s.1.toList s.2.toList (by simpa using h.left)
    (fun x hx => fit.1 x (Multiset.mem_toList.mp hx))
    (fun u hu => ⟨h.low u (Multiset.mem_toList.mp hu), fit.2 u (Multiset.mem_toList.mp hu)⟩)
  simpa only [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList] using
    (show (s.1.map Nat.factorial).prod = (s.2.map Nat.factorial).prod from h.eq)

private theorem left_in_summand (x : ℕ) (L : List Sides) (h : x ∈ L.sum.1) :
    ∃ t ∈ L, x ∈ t.1 := by
  induction L with
  | nil => simp at h
  | cons s L ih =>
    rw [List.sum_cons] at h
    rcases Multiset.mem_add.mp h with hs | hl
    · exact ⟨s,List.mem_cons_self,hs⟩
    obtain ⟨t,ht,hx⟩ := ih hl
    exact ⟨t,List.mem_cons_of_mem _ ht,hx⟩

private theorem summand_le {L : List Sides} {t : Sides} (ht : t ∈ L) : t ≤ L.sum := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem ht
  rw [List.sum_append,List.sum_cons,← add_assoc,add_comm _ t,add_assoc]
  exact ⟨Multiset.le_iff_exists_add.mpr ⟨_, rfl⟩, Multiset.le_iff_exists_add.mpr ⟨_, rfl⟩⟩

/-- A failure of the list is equivalent to containing an exceptional
primitive subidentity. There are only finitely many possible witnesses. -/
theorem residual :
    ∃ E : Finset Sides,
      (∀ t, t ∈ E ↔ Primitive t ∧ t ∉ fiveFormulas) ∧
      (∀ t ∈ E, ∃ x ∈ t.1, 128 < x) ∧
      ∀ s, IsIdentity s → (¬ Formulas s ↔ ∃ t ∈ E, t ≤ s) := by
  classical
  obtain ⟨B,hB,gen⟩ := finite_generation
  let E := B \ fiveFormulas
  have spec (t : Sides) : t ∈ E ↔ Primitive t ∧ t ∉ fiveFormulas := by
    simp only [E, Finset.mem_sdiff, hB]
  have bad (t : Sides) (ht : t ∈ E) : ∃ x ∈ t.1, 128 < x := by
    obtain ⟨hp,hout⟩ := (spec t).mp ht
    by_contra! h
    exact hout ((five_through_128 t).mp ⟨hp,h⟩)
  refine ⟨E,spec,bad,fun s hs => ⟨?_,?_⟩⟩
  · intro h
    have large : ∃ x ∈ s.1, 128 < x := by
      by_contra! small
      exact h ((through_128 s).mp ⟨hs,small⟩)
    obtain ⟨x,hx,hlt⟩ := large
    obtain ⟨L,hL,rfl⟩ := gen s hs
    obtain ⟨t,ht,hxt⟩ := left_in_summand x L hx
    refine ⟨t, (spec t).mpr ⟨(hB t).mp (hL t ht), ?_⟩, summand_le ht⟩
    intro h5
    exact hlt.not_ge (((five_through_128 t).mpr h5).2 x hxt)
  · rintro ⟨t,ht,hle⟩ h
    obtain ⟨x,hx,hlt⟩ := bad t ht
    exact hlt.not_ge (bounded_formulas s h x (Multiset.mem_of_le hle.1 hx))

/-- Equivalence with the finite primitive question. The exclusion of
additional primitive identities is a separate problem. -/
theorem classification_iff :
    (∀ s, IsIdentity s ↔ Formulas s) ↔
    (∀ t, Primitive t ↔ t ∈ fiveFormulas) := by
  constructor
  · intro h t
    refine ⟨fun hp => (five_through_128 t).mp ⟨hp,bounded_formulas _ ((h t).mp hp.1)⟩,
      fun ht => ((five_through_128 t).mpr ht).1⟩
  · intro h s
    obtain ⟨E,spec,_,imp⟩ := residual
    refine ⟨fun hs => ?_,fun hF => ((formulas_iff s).mpr hF).1⟩
    by_contra bad
    obtain ⟨t,ht,_⟩ := (imp s hs).mp bad
    obtain ⟨hp,hout⟩ := (spec t).mp ht
    exact hout ((h t).mp hp)

end Separated
