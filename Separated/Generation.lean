module

public import Separated.Primitive
public import Separated.Main

@[expose] public section

/-! # Finitely many primitive identities across both lists -/

noncomputable section
open Real Finset Hickerson Power373
namespace Separated

private theorem bounded :
    ∃ C : ℕ, ∀ s : Sides, IsIdentity s → (∀ x ∈ s.1, x < C) ∧ (∀ y ∈ s.2, y < C) := by
  obtain ⟨C,hC⟩ := uniform_bound
  refine ⟨C, ?_⟩
  intro s hs
  have e : (s.1.toList.map Nat.factorial).prod = (s.2.toList.map Nat.factorial).prod := by
    simpa only [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
      using (show (s.1.map Nat.factorial).prod = (s.2.map Nat.factorial).prod from hs.eq)
  have h := hC s.1.toList s.2.toList (by simpa using hs.left) (by simpa using hs.right)
    (fun y hy => hs.low y (Multiset.mem_toList.mp hy))
    (fun x hx y hy => hs.gap x (Multiset.mem_toList.mp hx) y (Multiset.mem_toList.mp hy)) e
  exact ⟨fun x hx => h x (List.mem_append.mpr (.inl (Multiset.mem_toList.mpr hx))),
    fun y hy => h y (List.mem_append.mpr (.inr (Multiset.mem_toList.mpr hy)))⟩

private theorem recover {C : ℕ} {s t : Multiset ℕ} (hs : ∀ x ∈ s, x < C)
    (hc : ∀ i : Fin C, s.count i.val ≤ t.count i.val) : s ≤ t := by
  refine Multiset.le_iff_count.mpr fun x => ?_
  by_cases hx : x ∈ s
  · exact hc ⟨x,hs x hx⟩
  · rw [Multiset.count_eq_zero_of_notMem hx]
    exact Nat.zero_le _

/-- Dickson's lemma applied to the counts of each argument on each side. -/
theorem primitives_finite : {s : Sides | Primitive s}.Finite := by
  classical
  obtain ⟨C,hC⟩ := bounded
  by_contra hi
  let f := Set.Infinite.natEmbedding {s : Sides | Primitive s} hi
  let g (k : ℕ) (i : Fin C) : ℕ × ℕ :=
    ((f k).val.1.count i.val,(f k).val.2.count i.val)
  have hq := WellQuasiOrdered.pi (ι := Fin C) (α := fun _ => ℕ × ℕ)
    (r := fun _ => (· ≤ ·)) (fun _ => wellQuasiOrdered_le)
  obtain ⟨j,k,hjk,le⟩ := hq g
  have hj : Primitive (f j).val := (f j).property
  have hk : Primitive (f k).val := (f k).property
  obtain ⟨hl,hr⟩ := hC _ hj.1
  have h : (f j).val ≤ (f k).val :=
    ⟨recover hl fun i => (le i).1, recover hr fun i => (le i).2⟩
  exact hjk.ne (f.injective (Subtype.ext (hk.2 _ hj.1 h)))

/-- Every separated equality factors into members of a fixed finite set.
The converse requires a common cutoff, as proved in Compatible.
Adding multisets means multiplying the corresponding factorial products. -/
theorem finite_generation :
    ∃ B : Finset Sides, (∀ t, t ∈ B ↔ Primitive t) ∧
      ∀ s : Sides, IsIdentity s → ∃ L : List Sides, (∀ t ∈ L, t ∈ B) ∧ L.sum = s := by
  classical
  refine ⟨primitives_finite.toFinset,fun t => Set.Finite.mem_toFinset _, ?_⟩
  intro s hs
  obtain ⟨L,hL,e⟩ := decomposition s hs
  exact ⟨L,fun t ht => (Set.Finite.mem_toFinset _).mpr (hL t ht),e⟩

end Separated
