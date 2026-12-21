module

public import AllPowers.Families

@[expose] public section

/-! # Free generators for the three factorial families

Lists record factorial arguments. Concatenating lists multiplies their
factorial products, and we identify lists that differ by a permutation.
There are two generators at 9 and 10, and one at 16. Only the second
generator at 9 has weight two.
-/

namespace AllPowers

def firstGenerator : ℕ → List ℕ
  | 9 => [7, 2, 3, 3]
  | 10 => [7, 3, 5]
  | 16 => [14, 2, 5]
  | _ => []

def secondGenerator : ℕ → List ℕ
  | 9 => [7, 7, 3, 3, 3, 4]
  | 10 => [7, 6]
  | _ => []

/-- Concatenate a copies of the first generator and b of the second. -/
def generatedList (n a b : ℕ) : List ℕ :=
  (List.replicate a (firstGenerator n)).flatten ++
    (List.replicate b (secondGenerator n)).flatten

def generatorWeight (n a b : ℕ) : ℕ := if n = 9 then a + 2*b else a + b

/-- The pair of counts encodes a list of weight e. At 16 the second count is zero. -/
def Generated (n e : ℕ) (l : List ℕ) (c : ℕ × ℕ) : Prop :=
  (n = 16 → c.2 = 0) ∧ e = generatorWeight n c.1 c.2 ∧
    l.Perm (generatedList n c.1 c.2)

variable {n e a b a' b' : ℕ} {l : List ℕ}

theorem generatedList_count (n a b u : ℕ) :
    (generatedList n a b).count u =
      a * (firstGenerator n).count u + b * (secondGenerator n).count u := by
  simp only [generatedList, List.count_append, List.count_flatten, List.map_replicate,
    List.sum_replicate_nat]

/-- Addition of count pairs corresponds to multiplying identities. -/
theorem generatedList_add (n a b a' b' : ℕ) :
    (generatedList n (a+a') (b+b')).Perm
      (generatedList n a b ++ generatedList n a' b') := by
  apply List.perm_iff_count.mpr
  intro u
  simp only [List.count_append, generatedList_count, Nat.add_mul]
  omega

/-- Distinct admissible count pairs give distinct lists modulo permutation,
even without specifying the exponent. -/
theorem generatedList_injective (hn : n = 9 ∨ n = 10 ∨ n = 16)
    (hb : n = 16 → b = 0) (hb' : n = 16 → b' = 0)
    (hp : (generatedList n a b).Perm (generatedList n a' b')) :
    a = a' ∧ b = b' := by
  rcases hn with rfl | rfl | rfl
  · simpa [generatedList_count, firstGenerator, secondGenerator] using
      And.intro (hp.count_eq 2) (hp.count_eq 4)
  · simpa [generatedList_count, firstGenerator, secondGenerator] using
      And.intro (hp.count_eq 3) (hp.count_eq 6)
  · refine ⟨?_, (hb rfl).trans (hb' rfl).symm⟩
    simpa [generatedList_count, firstGenerator, secondGenerator] using hp.count_eq 14

private theorem perm_nine (h : e = a + 2*b) :
    (generatedList 9 a b).Perm (List.replicate e 7 ++ List.replicate (e-2*b) 2 ++
      List.replicate (2*e-b) 3 ++ List.replicate b 4) := by
  apply List.perm_iff_count.mpr
  intro u
  simp only [generatedList_count, firstGenerator, secondGenerator, List.count_cons,
    List.count_nil, List.count_append, List.count_replicate]
  split_ifs <;> omega

private theorem perm_ten (h : e = a + b) :
    (generatedList 10 a b).Perm (List.replicate e 7 ++ List.replicate (e-b) 3 ++
      List.replicate (e-b) 5 ++ List.replicate b 6) := by
  apply List.perm_iff_count.mpr
  intro u
  simp only [generatedList_count, firstGenerator, secondGenerator, List.count_cons,
    List.count_nil, List.count_append, List.count_replicate]
  split_ifs <;> omega

private theorem perm_sixteen (a : ℕ) :
    (generatedList 16 a 0).Perm
      (List.replicate a 14 ++ List.replicate a 2 ++ List.replicate a 5) := by
  apply List.perm_iff_count.mpr
  intro u
  simp only [generatedList_count, firstGenerator, secondGenerator, List.count_cons,
    List.count_nil, List.count_append, List.count_replicate]
  split_ifs <;> omega

private theorem from_family (h : Families n e l) :
    ∃ c : ℕ × ℕ, Generated n e l c := by
  rcases h with ⟨rfl, j, hj, hp⟩ | ⟨rfl, j, hj, hp⟩ | ⟨rfl, hp⟩
  · have hw : e = (e - 2*j) + 2*j := by omega
    exact ⟨(e - 2*j, j), by simp, hw, hp.trans (perm_nine hw).symm⟩
  · have hw : e = (e - j) + j := by omega
    exact ⟨(e - j, j), by simp, hw, hp.trans (perm_ten hw).symm⟩
  · exact ⟨(e, 0), by simp, rfl, hp.trans (perm_sixteen e).symm⟩

private theorem to_family (hn : n = 9 ∨ n = 10 ∨ n = 16) {c : ℕ × ℕ}
    (h : Generated n e l c) : Families n e l := by
  obtain ⟨a, b⟩ := c
  obtain ⟨hb, hw, hp⟩ := h
  rcases hn with rfl | rfl | rfl
  · change e = a + 2*b at hw
    exact Or.inl ⟨rfl, b, by omega, hp.trans (perm_nine hw)⟩
  · change e = a + b at hw
    exact Or.inr (Or.inl ⟨rfl, b, by omega, hp.trans (perm_ten hw)⟩)
  · have hz : b = 0 := hb rfl
    subst b
    change e = a at hw
    subst e
    exact Or.inr (Or.inr ⟨rfl, hp.trans (perm_sixteen a)⟩)

private theorem family_bounds (h : Families n e l) :
    ∀ u ∈ l, 2 ≤ u ∧ u + 2 ≤ n := by
  intro u hu
  rcases h with ⟨rfl, j, _, hp⟩ | ⟨rfl, j, _, hp⟩ | ⟨rfl, hp⟩ <;>
    have hm := hp.mem_iff.mp hu <;>
    simp only [List.mem_append, List.mem_replicate] at hm <;> omega

/-- Every admissible count pair gives a solution at its prescribed weight. -/
theorem generatedList_solution (hn : n = 9 ∨ n = 10 ∨ n = 16)
    (hb : n = 16 → b = 0) :
    (∀ u ∈ generatedList n a b, 2 ≤ u ∧ u + 2 ≤ n) ∧
      n.factorial ^ generatorWeight n a b =
        ((generatedList n a b).map Nat.factorial).prod := by
  have h : Generated n (generatorWeight n a b) (generatedList n a b) (a, b) :=
    ⟨hb, rfl, List.Perm.refl _⟩
  exact ⟨family_bounds (to_family hn h), ofFamilies (to_family hn h)⟩

/-- A positive-power solution at 9, 10 or 16 is exactly a unique admissible
pair of generator counts, with no ordering imposed on its factorials. -/
theorem generators (hn : n = 9 ∨ n = 10 ∨ n = 16) (he : 0 < e) :
    ((∀ u ∈ l, 2 ≤ u ∧ u + 2 ≤ n) ∧ n.factorial ^ e = (l.map Nat.factorial).prod) ↔
      ∃! c : ℕ × ℕ, Generated n e l c := by
  constructor
  · rintro ⟨hl, eq⟩
    obtain ⟨c, hc⟩ := from_family ((families hn he hl).mp eq)
    refine ⟨c, hc, ?_⟩
    intro d hd
    have heq := generatedList_injective hn hd.1 hc.1 (hd.2.2.symm.trans hc.2.2)
    exact Prod.ext heq.1 heq.2
  · rintro ⟨c, hc, _⟩
    exact ⟨family_bounds (to_family hn hc), ofFamilies (to_family hn hc)⟩

/-- The weight-two generator at 9 cannot be obtained by multiplying two
weight-one solutions. Each weight-one solution lacks the argument 4. -/
theorem nine_square_primitive {u v : List ℕ}
    (hu : ∀ i ∈ u, 2 ≤ i ∧ i + 2 ≤ 9) (hv : ∀ i ∈ v, 2 ≤ i ∧ i + 2 ≤ 9)
    (eu : (9 : ℕ).factorial = (u.map Nat.factorial).prod)
    (ev : (9 : ℕ).factorial = (v.map Nat.factorial).prod) :
    ¬ (u ++ v).Perm (secondGenerator 9) := by
  have no_four (l : List ℕ) (hl : ∀ i ∈ l, 2 ≤ i ∧ i + 2 ≤ 9)
      (eq : (9 : ℕ).factorial = (l.map Nat.factorial).prod) : l.count 4 = 0 := by
    obtain ⟨⟨a, b⟩, ⟨_, hw, hp⟩, _⟩ :=
      (generators (n := 9) (e := 1) (Or.inl rfl) (by decide)).mp
        ⟨hl, by rw [pow_one, eq]⟩
    change 1 = a + 2*b at hw
    have hz : b = 0 := by omega
    simpa [generatedList_count, firstGenerator, secondGenerator, hz] using hp.count_eq 4
  intro hp
  have hc := hp.count_eq 4
  simp [no_four u hu eu, no_four v hv ev, secondGenerator] at hc

end AllPowers
