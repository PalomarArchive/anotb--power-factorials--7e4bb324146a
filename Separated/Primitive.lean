module

public import Separated.Base
public import Mathlib.Order.WellQuasiOrder
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Data.Multiset.Count

@[expose] public section

/-! # Primitive identities and generation by multiplication -/

noncomputable section
open Real Finset Hickerson Power373
namespace Separated

/-- The arguments on each side, with multiplicities and ignoring order. -/
abbrev Sides := Multiset ℕ × Multiset ℕ

def facProd (s : Multiset ℕ) : ℕ := (s.map Nat.factorial).prod

structure IsIdentity (s : Sides) : Prop where
  left : s.1 ≠ 0
  right : s.2 ≠ 0
  low : ∀ y ∈ s.2, 2 ≤ y
  gap : ∀ x ∈ s.1, ∀ y ∈ s.2, y + 2 ≤ x
  eq : facProd s.1 = facProd s.2

/-- No proper nonempty subidentity. Both comparisons are by multiplicity. -/
def Primitive (s : Sides) : Prop :=
  IsIdentity s ∧ ∀ t : Sides, IsIdentity t → t ≤ s → t = s

private theorem positive (s : Multiset ℕ) : 0 < facProd s := by
  apply Multiset.prod_pos
  intro a ha
  obtain ⟨n,_,rfl⟩ := Multiset.mem_map.mp ha
  exact Nat.factorial_pos _

private theorem ne_one {s : Multiset ℕ} (hs : s ≠ 0) (hl : ∀ x ∈ s, 2 ≤ x) :
    facProd s ≠ 1 := by
  obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero hs
  have h : x.factorial ∣ facProd s :=
    Multiset.dvd_prod (Multiset.mem_map.mpr ⟨x,hx,rfl⟩)
  have hc := Nat.le_of_dvd (positive _) h
  exact (Nat.one_lt_factorial.mpr (hl x hx)).trans_le hc |>.ne'

private theorem split {s t : Sides} (hs : IsIdentity s) (ht : IsIdentity t)
    (hts : t ≤ s) (hne : t ≠ s) : ∃ u : Sides, IsIdentity u ∧ s = t + u := by
  obtain ⟨a,ha⟩ := Multiset.le_iff_exists_add.mp hts.1
  obtain ⟨b,hb⟩ := Multiset.le_iff_exists_add.mp hts.2
  have eq : facProd a = facProd b := by
    have h := hs.eq
    rw [ha,hb] at h
    have mul (x y : Multiset ℕ) : facProd (x+y) = facProd x * facProd y := by
      simp [facProd]
    rw [mul,mul,ht.eq] at h
    exact Nat.eq_of_mul_eq_mul_left (positive _) h
  have proper : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    exact hne (Prod.ext (by simpa [h.1] using ha.symm) (by simpa [h.2] using hb.symm))
  have low (y : ℕ) (hy : y ∈ b) : 2 ≤ y :=
    hs.low y (by rw [hb]; exact Multiset.mem_add.mpr (.inr hy))
  have high (x : ℕ) (hx : x ∈ a) (y : ℕ) (hy : y ∈ s.2) : y + 2 ≤ x :=
    hs.gap x (by rw [ha]; exact Multiset.mem_add.mpr (.inr hx)) y hy
  have ha' : a ≠ 0 := by
    rintro h
    have hb' := proper.resolve_left (not_not.mpr h)
    apply ne_one hb' low
    simpa [h,facProd] using eq.symm
  have hb' : b ≠ 0 := by
    intro h
    obtain ⟨y,hy⟩ := Multiset.exists_mem_of_ne_zero hs.right
    apply ne_one ha' (fun x hx => le_trans (Nat.le_add_left _ _) (high x hx y hy))
    simpa [h,facProd] using eq
  refine ⟨(a,b),⟨ha',hb',low,?_,eq⟩,Prod.ext ha hb⟩
  intro x hx y hy
  exact high x hx y (by rw [hb]; exact Multiset.mem_add.mpr (.inr hy))

/-- Every identity is a product of primitive ones, with its exact multiplicities. -/
theorem decomposition (s : Sides) (hs : IsIdentity s) :
    ∃ L : List Sides, (∀ t ∈ L, Primitive t) ∧ L.sum = s := by
  generalize hm : s.1.card = m
  induction m using Nat.strong_induction_on generalizing s with
  | h m ih =>
    by_cases h : Primitive s
    · exact ⟨[s], by simpa using h, by simp⟩
    have hn : ¬∀ t : Sides, IsIdentity t → t ≤ s → t = s := fun H => h ⟨hs,H⟩
    push Not at hn
    obtain ⟨t,ht,hts,ne⟩ := hn
    obtain ⟨u,hu,he⟩ := split hs ht hts ne
    have he' : s.1.card = t.1.card + u.1.card := by rw [he]; simp
    have ht' := Multiset.card_pos.mpr ht.left
    have hu' := Multiset.card_pos.mpr hu.left
    obtain ⟨A,hA,ha⟩ := ih t.1.card (by omega) t ht rfl
    obtain ⟨B,hB,hb⟩ := ih u.1.card (by omega) u hu rfl
    exact ⟨A++B,fun r hr => (List.mem_append.mp hr).elim (hA r) (hB r),
      by rw [List.sum_append,ha,hb,he]⟩

end Separated
