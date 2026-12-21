module

public import Separated.Generation

@[expose] public section

/-! # Which products of primitive identities retain the gap? -/

noncomputable section
namespace Separated

/-- The integer n separates the arguments of the two factorial products. -/
def Fits (n : ℕ) (s : Sides) : Prop :=
  (∀ x ∈ s.1, n ≤ x) ∧ (∀ y ∈ s.2, y + 2 ≤ n)

private theorem sub_sum {L : List Sides} {s : Sides} (h : s ∈ L) : s ≤ L.sum := by
  induction L with
  | nil => simp at h
  | cons t L ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h'
    · exact ⟨Multiset.le_iff_exists_add.mpr ⟨_, rfl⟩, Multiset.le_iff_exists_add.mpr ⟨_, rfl⟩⟩
    · rw [add_comm]
      exact le_trans (ih h') ⟨Multiset.le_iff_exists_add.mpr ⟨_, rfl⟩,
        Multiset.le_iff_exists_add.mpr ⟨_, rfl⟩⟩

private theorem common_cutoff {L : List Sides} (h : IsIdentity L.sum) :
    ∃ n : ℕ, ∀ t ∈ L, Fits n t := by
  let ys := L.sum.2.toList
  have hn : ys ≠ [] := by simpa [ys] using h.right
  refine ⟨ys.max hn + 2, fun t ht => ?_⟩
  have le := sub_sum ht
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · exact h.gap x (Multiset.mem_of_le le.1 hx) _ (Multiset.mem_toList.mp (List.max_mem hn))
  · exact Nat.add_le_add_right (List.le_max_of_mem (show y ∈ ys from
      Multiset.mem_toList.mpr (Multiset.mem_of_le le.2 hy))) 2

private theorem sum_aligned {n : ℕ} (L : List Sides)
    (ne : L ≠ []) (h : ∀ t ∈ L, IsIdentity t ∧ Fits n t) :
    IsIdentity L.sum ∧ Fits n L.sum := by
  induction L with
  | nil => exact (ne rfl).elim
  | cons t L ih =>
    obtain ⟨ht,ft⟩ := h t List.mem_cons_self
    by_cases hL : L = []
    · simpa [hL] using (show IsIdentity t ∧ Fits n t from ⟨ht,ft⟩)
    obtain ⟨hs,fs⟩ := ih hL (fun u hu => h u (List.mem_cons_of_mem _ hu))
    rw [List.sum_cons]
    have ff : Fits n (t + L.sum) :=
      ⟨fun x hx => (Multiset.mem_add.mp hx).elim (ft.1 x) (fs.1 x),
       fun y hy => (Multiset.mem_add.mp hy).elim (ft.2 y) (fs.2 y)⟩
    have nz (a b : Multiset ℕ) (ha : a ≠ 0) : a + b ≠ 0 := by
      obtain ⟨u,hu⟩ := Multiset.exists_mem_of_ne_zero ha
      have mem : u ∈ a + b := Multiset.mem_add.mpr (.inl hu)
      intro he
      simp [he] at mem
    have mul (a b : Multiset ℕ) : facProd (a+b) = facProd a * facProd b := by simp [facProd]
    refine ⟨⟨nz _ _ ht.left, nz _ _ ht.right,
      fun y hy => (Multiset.mem_add.mp hy).elim (ht.low y) (hs.low y),
      fun x hx y hy => le_trans (ff.2 y hy) (ff.1 x hx), ?_⟩,ff⟩
    change facProd (t.1 + L.sum.1) = facProd (t.2 + L.sum.2)
    rw [mul,mul,ht.eq,hs.eq]

/-- A separated equality is precisely a nonempty product of primitive
equalities with a single common cutoff. Without it the gap may fail. -/
theorem exact_generation :
    ∃ B : Finset Sides, (∀ t, t ∈ B ↔ Primitive t) ∧
      ∀ s : Sides, IsIdentity s ↔
        ∃ (n : ℕ) (L : List Sides), L ≠ [] ∧ (∀ t ∈ L, t ∈ B ∧ Fits n t) ∧ L.sum = s := by
  obtain ⟨B,hB,h⟩ := finite_generation
  refine ⟨B,hB, fun s => ⟨?_,?_⟩⟩
  · intro hs
    obtain ⟨L,hL,rfl⟩ := h s hs
    obtain ⟨n,hn⟩ := common_cutoff hs
    have ne : L ≠ [] := by
      intro he
      exact hs.left (by simp [he])
    exact ⟨n,L,ne, fun t ht => ⟨hL t ht,hn t ht⟩,rfl⟩
  · rintro ⟨n,L,ne,hL,rfl⟩
    exact (sum_aligned (n := n) L ne fun t ht =>
      ⟨((hB t).mp (hL t ht).1).1,(hL t ht).2⟩).1

end Separated
