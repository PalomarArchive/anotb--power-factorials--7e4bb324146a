module

public import Hickerson.Residues

@[expose] public section

namespace Hickerson

/- The block has to be divisible by m! and have no prime divisor above m.
For n ≤ 16 these two tests leave five triples. -/
private def TinyTriple (n d m : ℕ) : Prop :=
  (n = 9 ∧ d = 2 ∧ m = 3) ∨ (n = 9 ∧ d = 2 ∧ m = 4) ∨
  (n = 10 ∧ d = 3 ∧ m = 5) ∨ (n = 10 ∧ d = 3 ∧ m = 6) ∨
  (n = 16 ∧ d = 2 ∧ m = 5)

set_option synthInstance.maxSize 1024 in
private theorem tiny_triples {n d m : ℕ} {l : List ℕ} (h : Case n d m l) (hn : n ≤ 16) :
    TinyTriple n d m := by
  have table : ∀ x y z : Fin 17, 2 ≤ y.val → 2 ≤ z.val → z.val + y.val ≤ x.val →
      z.val.factorial ∣ x.val.descFactorial y.val →
      (3 ∣ x.val.descFactorial y.val → 3 ≤ z.val) →
      (5 ∣ x.val.descFactorial y.val → 5 ≤ z.val) →
      (7 ∣ x.val.descFactorial y.val → 7 ≤ z.val) →
      (11 ∣ x.val.descFactorial y.val → 11 ≤ z.val) →
      (13 ∣ x.val.descFactorial y.val → 13 ≤ z.val) →
      TinyTriple x.val y.val z.val := by
    unfold TinyTriple
    decide +kernel
  have hmn := h.hnm
  have ht := table ⟨n, by omega⟩ ⟨d, by omega⟩ ⟨m, by omega⟩ h.hd h.hm hmn
  simp only [Nat.descFactorial_eq_prod_range] at ht
  exact ht (h.lowDvd le_rfl)
    (h.le_of_prime_dvd (by decide : Nat.Prime 3))
    (h.le_of_prime_dvd (by decide : Nat.Prime 5))
    (h.le_of_prime_dvd (by decide : Nat.Prime 7))
    (h.le_of_prime_dvd (by decide : Nat.Prime 11))
    (h.le_of_prime_dvd (by decide : Nat.Prime 13))

/-- After one maximal factor has been removed the only possible quotients are
1, 2, 3, 6 and 12. A quotient of 3 is impossible since all factors are even. -/
private theorem tiny_quotients (l : List ℕ) (hmin : ∀ i ∈ l, 2 ≤ i) :
    ((l.map Nat.factorial).prod = 1 → l.Perm []) ∧
    ((l.map Nat.factorial).prod = 2 → l.Perm [2]) ∧
    ((l.map Nat.factorial).prod ≠ 3) ∧
    ((l.map Nat.factorial).prod = 6 → l.Perm [3]) ∧
    ((l.map Nat.factorial).prod = 12 → l.Perm [3, 2]) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h1, h2, h3, h6, h12⟩ := ih (fun i hi => hmin i (List.mem_cons_of_mem a hi))
    have ha := hmin a (by simp)
    have pos : 0 < (l.map Nat.factorial).prod := by
      clear h1 h2 h3 h6 h12 hmin ih
      induction l with
      | nil => decide
      | cons b t ht => exact Nat.mul_pos b.factorial_pos ht
    simp only [List.map_cons, List.prod_cons]
    rcases show a = 2 ∨ a = 3 ∨ 4 ≤ a by omega with rfl | rfl | h4
    · rw [show Nat.factorial 2 = 2 by decide]
      exact ⟨by omega, fun h => (h1 (by omega)).cons 2, by omega, by omega,
        fun h => ((h6 (by omega)).cons 2).trans (.swap 3 2 [])⟩
    · rw [show Nat.factorial 3 = 6 by decide]
      exact ⟨by omega, by omega, by omega, fun h => (h1 (by omega)).cons 3,
        fun h => (h2 (by omega)).cons 3⟩
    · have hbig : 24 ≤ a.factorial * (l.map Nat.factorial).prod :=
        (Nat.factorial_le h4).trans (Nat.le_mul_of_pos_right _ pos)
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem Case.endgame {n d m : ℕ} {l : List ℕ} (h : Case n d m l) (hn : n ≤ 16) :
    Listed n d l := by
  have perm := List.perm_cons_erase h.mem
  have hp := (perm.map Nat.factorial).prod_eq
  rw [h.prod, List.map_cons, List.prod_cons, block, ← Nat.descFactorial_eq_prod_range] at hp
  obtain ⟨h1, h2, h3, h6, h12⟩ := tiny_quotients (l.erase m)
    (fun i hi => (h.bounds i (List.mem_of_mem_erase hi)).1)
  rcases tiny_triples h hn with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · change 72 = 6 * _ at hp
    exact .inl ⟨rfl, rfl, perm.trans ((h12 (by omega)).cons 3)⟩
  · change 72 = 24 * _ at hp
    omega
  · change 720 = 120 * _ at hp
    exact .inr (.inr (.inl ⟨rfl, rfl, perm.trans ((h6 (by omega)).cons 5)⟩))
  · change 720 = 720 * _ at hp
    exact .inr (.inl ⟨rfl, rfl, perm.trans ((h1 (by omega)).cons 6)⟩)
  · change 240 = 120 * _ at hp
    exact .inr (.inr (.inr ⟨rfl, rfl, perm.trans ((h2 (by omega)).cons 5)⟩))

end Hickerson
