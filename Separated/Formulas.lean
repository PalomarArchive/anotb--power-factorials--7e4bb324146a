module

public import Separated.Primitive
public import AllPowers.Families

@[expose] public section

/-! # Exact multiplicities for mixed 9 and 10 and for 16

The arguments on each side form a multiset. In the mixed case the
parameters a and b count 9 and 10 on the left, and j and u count 4
and 6 on the right. The order at 7 initially allows right argument 8
when the entire left side is 10. The remaining orders eliminate it.
-/

namespace Separated

open Finset

/-- The full identity on the two adjacent left arguments 9 and 10. -/
def mixedNineTen (a b j u : ℕ) : Sides :=
  (Multiset.replicate a 9 + Multiset.replicate b 10,
   Multiset.replicate (a+b) 7 + Multiset.replicate u 6 +
   Multiset.replicate (b-u) 5 + Multiset.replicate j 4 +
   Multiset.replicate (2*a+b-u-j) 3 + Multiset.replicate (a-2*j) 2)

/-- All three right multiplicities equal the multiplicity of 16. -/
def pureSixteen (e : ℕ) : Sides :=
  (Multiset.replicate e 16,
   Multiset.replicate e 14 + Multiset.replicate e 5 + Multiset.replicate e 2)

/-- The two disjoint families with their parameter constraints. -/
def Formulas (s : Sides) : Prop :=
  (∃ a b j u : ℕ, 0 < a+b ∧ 2*j ≤ a ∧ u ≤ b ∧ s = mixedNineTen a b j u) ∨
  (∃ e : ℕ, 0 < e ∧ s = pureSixteen e)

private theorem mixed_left {t : Multiset ℕ} (ht : ∀ x ∈ t, x = 9 ∨ x = 10) :
    t = Multiset.replicate (t.count 9) 9 + Multiset.replicate (t.count 10) 10 := by
  apply Multiset.ext.mpr
  intro x
  by_cases h9 : x = 9
  · subst x
    simp [Multiset.count_replicate]
  by_cases h10 : x = 10
  · subst x
    simp [Multiset.count_replicate]
  have hn : x ∉ t := fun hx => h10 ((ht x hx).resolve_left h9)
  simp [Multiset.count_replicate, Ne.symm h9, Ne.symm h10, hn]

/-- Three terms of Legendre's sum suffice through argument 10. -/
private def coeff (p t : ℕ) : ℕ := t/p + t/p^2 + t/p^3

private theorem coeff_eq {p t : ℕ} (hp : p.Prime) (ht : t ≤ 10) :
    t.factorial.factorization p = coeff p t := by
  have ht4 : t < p^4 := lt_of_lt_of_le (show t < 2^4 by omega)
    (Nat.pow_le_pow_left hp.two_le 4)
  rw [Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow' (by decide) ht4),
    show Ico 1 4 = ({1,2,3} : Finset ℕ) by decide]
  simp [coeff, add_assoc]

private theorem mixed_row {a b : ℕ} {t : Multiset ℕ} (ht : ∀ y ∈ t, y ≤ 8)
    (heq : (9 : ℕ).factorial ^ a * (10 : ℕ).factorial ^ b = facProd t)
    {p : ℕ} (hp : p.Prime) :
    a * coeff p 9 + b * coeff p 10 = ∑ y ∈ range 9, t.count y * coeff p y := by
  have hsub : t.toFinset ⊆ range 9 := by
    intro y hy
    exact mem_range.mpr (Nat.lt_succ_of_le (ht y (Multiset.mem_toFinset.mp hy)))
  have hprod : facProd t = ∏ y ∈ range 9, y.factorial ^ t.count y := by
    rw [facProd, Finset.prod_multiset_map_count]
    apply Finset.prod_subset hsub
    intro y _ hy
    rw [Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.mpr hy), pow_zero]
  have hn : ∀ y ∈ range 9, y.factorial ^ t.count y ≠ 0 :=
    fun y _ => pow_ne_zero _ (Nat.factorial_ne_zero y)
  calc
    _ = ((9 : ℕ).factorial ^ a * (10 : ℕ).factorial ^ b).factorization p := by
      rw [Nat.factorization_mul (pow_ne_zero _ (Nat.factorial_ne_zero _))
        (pow_ne_zero _ (Nat.factorial_ne_zero _)), Finsupp.add_apply,
        Nat.factorization_pow, Nat.factorization_pow,
        Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
        coeff_eq hp (by decide), coeff_eq hp (by decide)]
    _ = _ := by
      rw [heq, hprod, Nat.factorization_prod_apply hn]
      refine sum_congr rfl fun y hy => ?_
      have := mem_range.mp hy
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, coeff_eq hp (by omega)]

private theorem mixed_orders {a b : ℕ} {t : Multiset ℕ} (ht : ∀ y ∈ t, y ≤ 8)
    (hgap : a = 0 ∨ t.count 8 = 0)
    (heq : (9 : ℕ).factorial ^ a * (10 : ℕ).factorial ^ b = facProd t) :
    2 * t.count 4 ≤ a ∧ t.count 6 ≤ b ∧ t.count 8 = 0 ∧
      t.count 7 = a+b ∧ t.count 5 = b - t.count 6 ∧
      t.count 3 = 2*a+b-t.count 6-t.count 4 ∧ t.count 2 = a-2*t.count 4 := by
  have h₂ := mixed_row ht heq (by decide : Nat.Prime 2)
  have h₃ := mixed_row ht heq (by decide : Nat.Prime 3)
  have h₅ := mixed_row ht heq (by decide : Nat.Prime 5)
  have h₇ := mixed_row ht heq (by decide : Nat.Prime 7)
  norm_num [sum_range_succ, coeff] at h₂ h₃ h₅ h₇
  omega

/-- The parameters are the four indicated counts of the given identity. -/
theorem formula_nine_ten (s : Sides) (h : IsIdentity s)
    (hx : ∀ x ∈ s.1, x = 9 ∨ x = 10) :
    0 < s.1.count 9 + s.1.count 10 ∧ 2 * s.2.count 4 ≤ s.1.count 9 ∧
      s.2.count 6 ≤ s.1.count 10 ∧
      s = mixedNineTen (s.1.count 9) (s.1.count 10) (s.2.count 4) (s.2.count 6) := by
  have left := mixed_left hx
  have pos := Multiset.card_pos.mpr h.left
  rw [left, Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate] at pos
  have ht (y : ℕ) (hy : y ∈ s.2) : y ≤ 8 := by
    obtain ⟨x, hxm⟩ := Multiset.exists_mem_of_ne_zero h.left
    have := h.gap x hxm y hy
    rcases hx x hxm with rfl | rfl <;> omega
  have hg : s.1.count 9 = 0 ∨ s.2.count 8 = 0 := by
    by_cases hn : 9 ∈ s.1
    · exact Or.inr (Multiset.count_eq_zero_of_notMem
        (fun h8 => (by decide : ¬ (8 : ℕ) + 2 ≤ 9) (h.gap 9 hn 8 h8)))
    · exact Or.inl (Multiset.count_eq_zero_of_notMem hn)
  have heq := h.eq
  rw [left] at heq
  have heq' : (9 : ℕ).factorial ^ s.1.count 9 *
      (10 : ℕ).factorial ^ s.1.count 10 = facProd s.2 := by
    simpa only [facProd, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
      Multiset.prod_replicate] using heq
  obtain ⟨hj, hu, h8, h7, h5, h3, h2⟩ := mixed_orders ht hg heq'
  refine ⟨pos, hj, hu, Prod.ext left (Multiset.ext.mpr ?_)⟩
  intro y
  by_cases hb : 2 ≤ y ∧ y ≤ 8
  · obtain ⟨ly, ry⟩ := hb
    interval_cases y <;> simp [mixedNineTen, Multiset.count_replicate, h8, h7, h5, h3, h2]
  · have hm : y ∉ s.2 := fun hy => hb ⟨h.low y hy, ht y hy⟩
    rw [Multiset.count_eq_zero_of_notMem hm, eq_comm, Multiset.count_eq_zero]
    simp only [mixedNineTen, Multiset.mem_add, Multiset.mem_replicate]
    omega

/-- The 16 case follows from the single-index classification. -/
theorem formula_sixteen (s : Sides) (h : IsIdentity s)
    (hx : ∀ x ∈ s.1, x = 16) :
    0 < s.1.card ∧ s = pureSixteen s.1.card := by
  have pos := Multiset.card_pos.mpr h.left
  have left := Multiset.eq_replicate_of_mem hx
  have heq := h.eq
  rw [left] at heq
  have heq' : (16 : ℕ).factorial ^ s.1.card = (s.2.toList.map Nat.factorial).prod := by
    simpa only [facProd, Multiset.map_replicate, Multiset.prod_replicate,
      ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList] using heq
  have h16 : 16 ∈ s.1 := by rw [left]; exact Multiset.mem_replicate.mpr ⟨pos.ne', rfl⟩
  have hy (y : ℕ) (hm : y ∈ s.2.toList) : 2 ≤ y ∧ y + 2 ≤ 16 :=
    ⟨h.low y (Multiset.mem_toList.mp hm), h.gap 16 h16 y (Multiset.mem_toList.mp hm)⟩
  have hf := (AllPowers.families (Or.inr (Or.inr rfl)) pos hy).mp heq'
  refine ⟨pos, Prod.ext left ?_⟩
  rcases hf with ⟨h9, _⟩ | ⟨h10, _⟩ | ⟨_, hp⟩
  · contradiction
  · contradiction
  · have he := Multiset.coe_eq_coe.mpr hp
    simp only [Multiset.coe_toList, ← Multiset.coe_add, Multiset.coe_replicate] at he
    exact he.trans (add_right_comm _ _ _)

private theorem mixed_product {a b j u : ℕ} (hj : 2*j ≤ a) (hu : u ≤ b) :
    facProd (mixedNineTen a b j u).1 = facProd (mixedNineTen a b j u).2 := by
  simp only [mixedNineTen, facProd, Multiset.map_add, Multiset.prod_add,
    Multiset.map_replicate, Multiset.prod_replicate]
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hu
  rw [show u+d-u = d by omega, show 2*j+c-2*j = c by omega,
    show 2*(2*j+c)+(u+d)-u-j = 3*j+2*c+d by omega]
  have h9 : (9 : ℕ).factorial = (7 : ℕ).factorial * (3 : ℕ).factorial^2 *
      (2 : ℕ).factorial := by decide +kernel
  have h99 : (9 : ℕ).factorial^2 = (7 : ℕ).factorial^2 * (4 : ℕ).factorial *
      (3 : ℕ).factorial^3 := by decide +kernel
  have h10 : (10 : ℕ).factorial = (7 : ℕ).factorial * (6 : ℕ).factorial := by decide +kernel
  have h10' : (10 : ℕ).factorial = (7 : ℕ).factorial * (5 : ℕ).factorial *
      (3 : ℕ).factorial := by decide +kernel
  rw [pow_add (9 : ℕ).factorial, pow_mul, pow_add (10 : ℕ).factorial, h99, h9,
    congrArg (fun x : ℕ => x^u) h10, h10']
  simp only [pow_add, pow_mul, mul_pow]
  ring

theorem mixedNineTen_identity {a b j u : ℕ} (hp : 0 < a+b) (hj : 2*j ≤ a)
    (hu : u ≤ b) : IsIdentity (mixedNineTen a b j u) := by
  refine ⟨Multiset.card_pos.mp ?_, Multiset.card_pos.mp ?_, ?_, ?_, mixed_product hj hu⟩
  · simpa [mixedNineTen] using hp
  · simp only [mixedNineTen, Multiset.card_add, Multiset.card_replicate]
    omega
  · intro y hy
    simp only [mixedNineTen, Multiset.mem_add, Multiset.mem_replicate] at hy
    omega
  · intro x hx y hy
    simp only [mixedNineTen, Multiset.mem_add, Multiset.mem_replicate] at hx hy
    omega

theorem pureSixteen_identity {e : ℕ} (hp : 0 < e) : IsIdentity (pureSixteen e) := by
  refine ⟨Multiset.card_pos.mp ?_, Multiset.card_pos.mp ?_, ?_, ?_, ?_⟩
  · simpa [pureSixteen] using hp
  · simp only [pureSixteen, Multiset.card_add, Multiset.card_replicate]
    omega
  · intro y hy
    simp only [pureSixteen, Multiset.mem_add, Multiset.mem_replicate] at hy
    omega
  · intro x hx y hy
    simp only [pureSixteen, Multiset.mem_add, Multiset.mem_replicate] at hx hy
    omega
  · have one : (16 : ℕ).factorial = (14 : ℕ).factorial *
        (5 : ℕ).factorial * (2 : ℕ).factorial := by decide +kernel
    simp only [pureSixteen, facProd, Multiset.map_add, Multiset.prod_add,
      Multiset.map_replicate, Multiset.prod_replicate, one, mul_pow]

theorem formulas (s : Sides) (h : IsIdentity s)
    (hx : (∀ x ∈ s.1, x = 9 ∨ x = 10) ∨ ∀ x ∈ s.1, x = 16) : Formulas s := by
  rcases hx with hx | hx
  · exact Or.inl ⟨_, _, _, _, formula_nine_ten s h hx⟩
  · exact Or.inr ⟨_, formula_sixteen s h hx⟩

/-- Both directions include the nonemptiness and separation conditions. -/
theorem formulas_iff (s : Sides) :
    (IsIdentity s ∧ ((∀ x ∈ s.1, x = 9 ∨ x = 10) ∨ ∀ x ∈ s.1, x = 16)) ↔
      Formulas s := by
  refine ⟨fun h => formulas s h.1 h.2, ?_⟩
  rintro (⟨a, b, j, u, hp, hj, hu, rfl⟩ | ⟨e, hp, rfl⟩)
  · refine ⟨mixedNineTen_identity hp hj hu, Or.inl ?_⟩
    intro x hx
    simp only [mixedNineTen, Multiset.mem_add, Multiset.mem_replicate] at hx
    omega
  · exact ⟨pureSixteen_identity hp, Or.inr fun _ hx => Multiset.eq_of_mem_replicate hx⟩

/-- The four parameters are uniquely recoverable from the two multisets. -/
theorem mixedNineTen_injective {a b j u a' b' j' u' : ℕ}
    (h : mixedNineTen a b j u = mixedNineTen a' b' j' u') :
    a = a' ∧ b = b' ∧ j = j' ∧ u = u' := by
  have left := congrArg Prod.fst h
  have right := congrArg Prod.snd h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [mixedNineTen, Multiset.count_replicate] using congrArg (Multiset.count 9) left
  · simpa [mixedNineTen, Multiset.count_replicate] using congrArg (Multiset.count 10) left
  · simpa [mixedNineTen, Multiset.count_replicate] using congrArg (Multiset.count 4) right
  · simpa [mixedNineTen, Multiset.count_replicate] using congrArg (Multiset.count 6) right

theorem pureSixteen_injective {e e' : ℕ} (h : pureSixteen e = pureSixteen e') : e = e' := by
  simpa [pureSixteen] using congrArg (fun s : Sides => s.1.card) h

/-! ## Generator multiplicities and primitive identities -/

/-- Addition of sides multiplies the identities. These four multiplicities
are respectively the counts of 2, 4, 6 and 5 on the right. -/
theorem mixedNineTen_expansion {a b j u : ℕ} (hj : 2*j ≤ a) (hu : u ≤ b) :
    mixedNineTen a b j u =
      (a-2*j) • mixedNineTen 1 0 0 0 + j • mixedNineTen 2 0 1 0 +
      u • mixedNineTen 0 1 0 1 + (b-u) • mixedNineTen 0 1 0 0 := by
  apply Prod.ext
  · apply Multiset.ext.mpr
    intro i
    simp only [mixedNineTen, Prod.fst_add, Prod.smul_fst, Multiset.count_nsmul,
      Multiset.count_add, Multiset.count_replicate]
    split_ifs <;> omega
  · apply Multiset.ext.mpr
    intro i
    simp only [mixedNineTen, Prod.snd_add, Prod.smul_snd, Multiset.count_nsmul,
      Multiset.count_add, Multiset.count_replicate]
    split_ifs <;> omega

theorem pureSixteen_expansion (e : ℕ) : pureSixteen e = e • pureSixteen 1 := by
  apply Prod.ext
  · simp only [pureSixteen, Prod.smul_fst, Multiset.nsmul_replicate, mul_one]
  · simp only [pureSixteen, Prod.smul_snd, nsmul_add, Multiset.nsmul_replicate, mul_one]

/-- Inclusion of two legal mixed identities amounts to comparing the
multiplicities of the four generators separately. -/
theorem mixedNineTen_le_iff {a b j u A B J U : ℕ} (hj : 2*j ≤ a) (hu : u ≤ b)
    (hJ : 2*J ≤ A) (hU : U ≤ B) :
    mixedNineTen a b j u ≤ mixedNineTen A B J U ↔
      a - 2*j ≤ A - 2*J ∧ j ≤ J ∧ u ≤ U ∧ b-u ≤ B-U := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [mixedNineTen, Multiset.count_replicate] using Multiset.count_le_of_le 2 h.2
    · simpa [mixedNineTen, Multiset.count_replicate] using Multiset.count_le_of_le 4 h.2
    · simpa [mixedNineTen, Multiset.count_replicate] using Multiset.count_le_of_le 6 h.2
    · simpa [mixedNineTen, Multiset.count_replicate] using Multiset.count_le_of_le 5 h.2
  · rintro ⟨h₂,h₄,h₆,h₅⟩
    unfold mixedNineTen
    constructor
    · exact add_le_add (Multiset.replicate_mono 9 (by omega : a ≤ A))
        (Multiset.replicate_mono 10 (by omega : b ≤ B))
    · exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
        (Multiset.replicate_mono 7 (by omega : a+b ≤ A+B))
        (Multiset.replicate_mono 6 h₆))
        (Multiset.replicate_mono 5 h₅))
        (Multiset.replicate_mono 4 h₄))
        (Multiset.replicate_mono 3 (by omega : 2*a+b-u-j ≤ 2*A+B-U-J)))
        (Multiset.replicate_mono 2 h₂)

private theorem mixed_primitive_of_one {a b j u : ℕ}
    (hp : 0 < a+b) (hj : 2*j ≤ a) (hu : u ≤ b) (hone : a-2*j+j+u+(b-u) = 1) :
    Primitive (mixedNineTen a b j u) := by
  refine ⟨mixedNineTen_identity hp hj hu, ?_⟩
  intro t ht hle
  have hx (x : ℕ) (hm : x ∈ t.1) : x = 9 ∨ x = 10 := by
    have h := Multiset.mem_of_le hle.1 hm
    simp only [mixedNineTen, Multiset.mem_add, Multiset.mem_replicate] at h
    omega
  obtain ⟨hp', hj', hu', eq⟩ := formula_nine_ten t ht hx
  rw [eq] at hle ⊢
  obtain ⟨h₂, h₄, h₆, h₅⟩ := (mixedNineTen_le_iff hj' hu' hj hu).mp hle
  have ha : t.1.count 9 = a := by omega
  have hb : t.1.count 10 = b := by omega
  have h4 : t.2.count 4 = j := by omega
  have h6 : t.2.count 6 = u := by omega
  rw [ha, hb, h4, h6]

private theorem pure_sixteen_primitive : Primitive (pureSixteen 1) := by
  refine ⟨pureSixteen_identity (by decide), ?_⟩
  intro t ht hle
  have hx : ∀ x ∈ t.1, x = 16 := fun _ hm =>
    Multiset.eq_of_mem_replicate (Multiset.mem_of_le hle.1 hm)
  obtain ⟨hp, eq⟩ := formula_sixteen t ht hx
  have hc : t.1.card ≤ 1 := by simpa [pureSixteen] using Multiset.card_mono hle.1
  exact eq.trans (congrArg pureSixteen (by omega))

/-- The primitive identities with these left arguments, including the
weight-two identity at 9. -/
def fiveFormulas : Finset Sides :=
  {mixedNineTen 1 0 0 0, mixedNineTen 2 0 1 0, mixedNineTen 0 1 0 1,
    mixedNineTen 0 1 0 0, pureSixteen 1}

theorem fiveFormulas_card : fiveFormulas.card = 5 := by decide +kernel

theorem primitive_formulas_iff (s : Sides) :
    (Primitive s ∧ ((∀ x ∈ s.1, x = 9 ∨ x = 10) ∨ ∀ x ∈ s.1, x = 16)) ↔
      s ∈ fiveFormulas := by
  simp only [fiveFormulas, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hs, hx⟩
    rcases formulas s hs.1 hx with ⟨a, b, j, u, hp, hj, hu, rfl⟩ | ⟨e, hp, rfl⟩
    · have sub (A B J U : ℕ) (h : 0 < A+B) (hJ : 2*J ≤ A) (hU : U ≤ B)
          (hle : A - 2*J ≤ a - 2*j ∧ J ≤ j ∧ U ≤ u ∧ B-U ≤ b-u) :
          mixedNineTen a b j u = mixedNineTen A B J U :=
        (hs.2 _ (mixedNineTen_identity h hJ hU)
          ((mixedNineTen_le_iff hJ hU hj hu).mpr hle)).symm
      by_cases h₂ : 0 < a - 2*j
      · exact .inl (sub 1 0 0 0 (by decide) (by decide) (by decide) (by omega))
      by_cases h₄ : 0 < j
      · exact .inr (.inl (sub 2 0 1 0 (by decide) (by decide) (by decide) (by omega)))
      by_cases h₆ : 0 < u
      · exact .inr (.inr (.inl (sub 0 1 0 1 (by decide) (by decide) (by decide) (by omega))))
      exact .inr (.inr (.inr (.inl
        (sub 0 1 0 0 (by decide) (by decide) (by decide) (by omega)))))
    · have hle : pureSixteen 1 ≤ pureSixteen e :=
        ⟨Multiset.replicate_mono 16 hp,
          add_le_add (add_le_add (Multiset.replicate_mono 14 hp)
            (Multiset.replicate_mono 5 hp)) (Multiset.replicate_mono 2 hp)⟩
      exact .inr (.inr (.inr (.inr (hs.2 _ pure_sixteen_primitive.1 hle).symm)))
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨mixed_primitive_of_one (by decide) (by decide) (by decide) (by decide),
        .inl (by simp [mixedNineTen])⟩
    · exact ⟨mixed_primitive_of_one (by decide) (by decide) (by decide) (by decide),
        .inl (by simp [mixedNineTen])⟩
    · exact ⟨mixed_primitive_of_one (by decide) (by decide) (by decide) (by decide),
        .inl (by simp [mixedNineTen])⟩
    · exact ⟨mixed_primitive_of_one (by decide) (by decide) (by decide) (by decide),
        .inl (by simp [mixedNineTen])⟩
    · exact ⟨pure_sixteen_primitive, .inr fun _ hx => Multiset.eq_of_mem_replicate hx⟩

end Separated
