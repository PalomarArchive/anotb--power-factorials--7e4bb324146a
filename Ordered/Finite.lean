module

public import Ordered.Arithmetic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section
noncomputable section
open Real Finset
namespace Ordered

private def words {α : Type} [DecidableEq α] (A : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | n+1 => insert [] ((A ×ˢ words A n).image fun z => z.1 :: z.2)

private theorem mem_words {α : Type} [DecidableEq α] {A : Finset α}
    {xs : List α} {n : ℕ} (hn : xs.length ≤ n) (h : ∀ a ∈ xs, a ∈ A) :
    xs ∈ words A n := by
  induction n generalizing xs with
  | zero =>
    have : xs = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this,words]
  | succ n ih =>
    cases xs with
    | nil => simp [words]
    | cons a xs =>
      simp only [List.length_cons] at hn
      rw [words]
      refine mem_insert_of_mem (mem_image.mpr ⟨(a,xs), ?_,rfl⟩)
      exact mem_product.mpr ⟨h _ List.mem_cons_self,
        ih (Nat.le_of_succ_le_succ hn) (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

private theorem entries_le_sum (us : List ℕ) (hu : ∀ u ∈ us, 2 ≤ u) :
    us.length ≤ us.sum ∧ ∀ u ∈ us, u ≤ us.sum := by
  induction us with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨hl,h⟩ := ih fun u h => hu u (List.mem_cons_of_mem _ h)
    have hv := hu v List.mem_cons_self
    rw [List.length_cons,List.sum_cons]
    refine ⟨by omega,fun u hmem => ?_⟩
    rcases List.mem_cons.mp hmem with rfl | h'
    · omega
    have := h u h'
    omega

/-- For fixed left length, even summing over all right lengths gives
only finitely many ordered solutions. Equal factors and permutations
of the pairs are permitted. -/
def FiniteAt (s : ℕ) : Prop :=
  {p : List (ℕ × ℕ) × List ℕ |
    p.1.length = s ∧ p.1 ≠ [] ∧
    (∀ x ∈ p.1, x.2 + 2 ≤ x.1) ∧
    (∀ x ∈ p.1, 2 ≤ x.2) ∧
    (∀ x ∈ p.1, ∀ u ∈ p.2, u ≤ x.2) ∧
    (∀ u ∈ p.2, 2 ≤ u) ∧
    (p.1.map fun x => x.1.factorial).prod =
      (p.1.map fun x => x.2.factorial).prod * (p.2.map Nat.factorial).prod}.Finite

theorem finite_from_bound {e C : ℝ} (h : BoundAt e C) (s : ℕ) : FiniteAt s := by
  let B := C * (s:ℝ)^e
  let N := ⌈B⌉₊
  let M := ⌈exp B⌉₊
  let A := range (M+1)
  let W := words (A ×ˢ A) s ×ˢ words (range (N+1)) N
  apply W.finite_toSet.subset
  rintro ⟨xs,us⟩ ⟨hlen,hx,hgap,hlow,hcut,hus,heq⟩
  change xs.length = s at hlen
  have bound := h xs us hx hgap hlow hcut hus heq
  rw [hlen] at bound
  have usN : us.sum ≤ N := Nat.cast_le.mp (bound.1.trans (Nat.le_ceil B))
  obtain ⟨ul,um⟩ := entries_le_sum us hus
  refine mem_product.mpr ⟨mem_words hlen.le ?_, mem_words (ul.trans usN) ?_⟩
  · intro x hmem
    have g := hgap x hmem
    have pos : 0 < (x.1:ℝ) := Nat.cast_pos.mpr (by omega)
    have step : (x.1:ℝ) ≤ exp B := (Real.log_le_iff_le_exp pos).mp (bound.2 x hmem)
    have hM : x.1 ≤ M := Nat.cast_le.mp (step.trans (Nat.le_ceil (exp B)))
    exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  · intro u hm
    exact mem_range.mpr (Nat.lt_succ_of_le ((um u hm).trans usN))

end Ordered
