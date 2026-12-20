module

public import AllPowers.Families

@[expose] public section

/-! # Classification through 128 for all positive exponents

For each excluded index we supply two lists of primes. The sum of the
valuations on the first list is at most that on the second list for all
admissible factors, and strictly greater at the top factorial. Repeated
primes simply give integer coefficients. The theorem checking the
separation argument has no cutoff.
-/

namespace AllPowers

open Finset

variable {n e : ℕ} {l : List ℕ}

/-- A nonnegative integer linear combination of prime valuations. -/
def charge (ps : List ℕ) (x : ℕ) : ℕ := (ps.map fun p => x.factorization p).sum

lemma charge_mul (ps : List ℕ) {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    charge ps (x*y) = charge ps x + charge ps y := by
  simp only [charge, Nat.factorization_mul hx hy, Finsupp.add_apply, List.sum_map_add]

lemma charge_pow (ps : List ℕ) (x e : ℕ) :
    charge ps (x^e) = e * charge ps x := by
  induction ps with
  | nil => simp [charge]
  | cons p ps ih =>
    simp only [charge, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.mul_add]

private lemma charge_prod_le (s t : List ℕ) (h : ∀ u ∈ l, charge s u.factorial ≤ charge t u.factorial) :
    charge s (l.map Nat.factorial).prod ≤ charge t (l.map Nat.factorial).prod := by
  induction l with
  | nil => simp [charge]
  | cons u l ih =>
    have hn : (l.map Nat.factorial).prod ≠ 0 := by
      have hpos : 0 < (l.map Nat.factorial).prod := by
        clear ih h
        induction l with
        | nil => simp
        | cons a l ih =>
          rw [List.map_cons, List.prod_cons]
          exact Nat.mul_pos (Nat.factorial_pos a) ih
      exact hpos.ne'
    rw [List.map_cons, List.prod_cons, charge_mul s (Nat.factorial_ne_zero u) hn,
      charge_mul t (Nat.factorial_ne_zero u) hn]
    exact Nat.add_le_add (h _ List.mem_cons_self)
      (ih fun v hv => h v (List.mem_cons_of_mem _ hv))

/-- A single separating inequality rules out every positive exponent. -/
theorem excludeByCharges (s t : List ℕ) (he : 0 < e)
    (big : charge t n.factorial < charge s n.factorial)
    (small : ∀ u ∈ l, charge s u.factorial ≤ charge t u.factorial) :
    n.factorial ^ e ≠ (l.map Nat.factorial).prod := by
  intro eq
  have h := charge_prod_le s t small
  rw [← eq, charge_pow, charge_pow] at h
  exact (Nat.mul_lt_mul_of_pos_left big he).not_ge h

/-! The checker below uses small quotients, so no factorial is evaluated
by the finite search. Seven terms suffice up to and including 128. -/

private def price (p u : ℕ) : ℕ :=
  u/p + u/p^2 + u/p^3 + u/p^4 + u/p^5 + u/p^6 + u/p^7

private def prices (ps : List ℕ) (u : ℕ) : ℕ := (ps.map fun p => price p u).sum

private lemma price_eq {p u : ℕ} (hp : p.Prime) (hu : u ≤ 128) :
    u.factorial.factorization p = price p u := by
  have ht : u < p^8 := lt_of_lt_of_le (show u < 2^8 by omega)
    (Nat.pow_le_pow_left hp.two_le 8)
  rw [Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow' (by decide) ht),
    show Ico 1 8 = ({1,2,3,4,5,6,7} : Finset ℕ) by decide]
  simp [price, add_assoc]

private def primes (ps : List ℕ) : Bool := ps.all fun p => decide p.Prime

private lemma prices_eq {ps : List ℕ} {u : ℕ} (h : primes ps) (hu : u ≤ 128) :
    charge ps u.factorial = prices ps u := by
  have hs := List.all_eq_true.mp h
  unfold charge prices
  exact congrArg List.sum (List.map_congr_left fun p hp =>
    price_eq (of_decide_eq_true (hs p hp)) hu)

private def check (n : ℕ) (s t : List ℕ) : Bool :=
  primes s && primes t && decide (prices t n < prices s n) &&
    (List.range (n-1)).all fun u => decide (prices s u ≤ prices t u)

private theorem check_sound {s t : List ℕ} (hn : n ≤ 128)
    (hc : check n s t) (he : 0 < e) (hl : ∀ u ∈ l, 2 ≤ u ∧ u + 2 ≤ n) :
    n.factorial ^ e ≠ (l.map Nat.factorial).prod := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at hc
  obtain ⟨⟨⟨hs,ht⟩,hbig⟩,hsmall⟩ := hc
  apply excludeByCharges s t he
  · rw [prices_eq hs hn, prices_eq ht hn]
    exact hbig
  · intro u hu
    have := hl u hu
    rw [prices_eq hs (by omega : u ≤ 128), prices_eq ht (by omega : u ≤ 128)]
    exact hsmall u (by omega)

/-- The index is the position in the list. Empty rows are for 0, 1 and
the three indices covered by the family theorem. -/
private def rows : List (List ℕ × List ℕ) :=
  [
    ([], []), -- 0
    ([], []), -- 1
    ([2], []), -- 2
    ([3], []), -- 3
    ([3], []), -- 4
    ([5], []), -- 5
    ([5], []), -- 6
    ([7], []), -- 7
    ([7], []), -- 8
    ([], []), -- 9
    ([], []), -- 10
    ([11], []), -- 11
    ([11], []), -- 12
    ([13], []), -- 13
    ([13], []), -- 14
    ([3, 5, 5], [2]), -- 15
    ([], []), -- 16
    ([17], []), -- 17
    ([17], []), -- 18
    ([19], []), -- 19
    ([19], []), -- 20
    ([5, 7, 19, 19, 19], [3]), -- 21
    ([11, 11, 19], [5]), -- 22
    ([23], []), -- 23
    ([23], []), -- 24
    ([5, 7, 11], [3]), -- 25
    ([13, 23], [11]), -- 26
    ([13, 23], [11]), -- 27
    ([3, 5, 7, 23, 23, 23], [2]), -- 28
    ([29], []), -- 29
    ([29], []), -- 30
    ([31], []), -- 31
    ([31], []), -- 32
    ([11, 31, 31], [7]), -- 33
    ([17, 31], [13]), -- 34
    ([17, 31], [13]), -- 35
    ([3, 7, 11, 17, 17, 17, 17, 17], [2]), -- 36
    ([37], []), -- 37
    ([37], []), -- 38
    ([19, 37], [17]), -- 39
    ([13, 37], [11]), -- 40
    ([41], []), -- 41
    ([41], []), -- 42
    ([43], []), -- 43
    ([43], []), -- 44
    ([11, 19, 43], [7]), -- 45
    ([23, 43], [17]), -- 46
    ([47], []), -- 47
    ([47], []), -- 48
    ([7, 23, 47], [5]), -- 49
    ([5, 7, 23, 47], [3]), -- 50
    ([17, 23], [11]), -- 51
    ([13, 47], [11]), -- 52
    ([53], []), -- 53
    ([53], []), -- 54
    ([11, 23, 53, 53], [7]), -- 55
    ([11, 11, 53, 53, 53, 53], [5]), -- 56
    ([19, 53], [17]), -- 57
    ([29, 53], [23]), -- 58
    ([59], []), -- 59
    ([59], []), -- 60
    ([61], []), -- 61
    ([61], []), -- 62
    ([31, 61], [23]), -- 63
    ([7, 31, 31, 61], [5]), -- 64
    ([13, 61], [11]), -- 65
    ([11, 13, 31, 31, 61], [5]), -- 66
    ([67], []), -- 67
    ([67], []), -- 68
    ([23, 67], [19]), -- 69
    ([23, 67], [19]), -- 70
    ([71], []), -- 71
    ([71], []), -- 72
    ([73], []), -- 73
    ([73], []), -- 74
    ([37, 73], [29]), -- 75
    ([19, 73], [17]), -- 76
    ([19, 73], [17]), -- 77
    ([11, 13, 19, 73, 73], [5]), -- 78
    ([79], []), -- 79
    ([79], []), -- 80
    ([3, 5, 7, 37, 37, 37, 79, 79], [2]), -- 81
    ([41, 79], [29]), -- 82
    ([83], []), -- 83
    ([83], []), -- 84
    ([17, 83, 83], [13]), -- 85
    ([43, 83], [29]), -- 86
    ([43, 83], [31]), -- 87
    ([29, 83], [23]), -- 88
    ([89], []), -- 89
    ([89], []), -- 90
    ([13, 89, 89], [11]), -- 91
    ([23, 89], [19]), -- 92
    ([31, 89], [29]), -- 93
    ([47, 89], [37]), -- 94
    ([47, 89], [37]), -- 95
    ([19, 89], [17]), -- 96
    ([97], []), -- 97
    ([97], []), -- 98
    ([7, 31, 31, 97], [5]), -- 99
    ([5, 11, 11, 31, 47, 97, 97], [3]), -- 100
    ([101], []), -- 101
    ([101], []), -- 102
    ([103], []), -- 103
    ([103], []), -- 104
    ([13, 103, 103], [11]), -- 105
    ([53, 103], [37]), -- 106
    ([107], []), -- 107
    ([107], []), -- 108
    ([109], []), -- 109
    ([109], []), -- 110
    ([37, 109], [29]), -- 111
    ([37, 109], [29]), -- 112
    ([113], []), -- 113
    ([113], []), -- 114
    ([19, 113], [17]), -- 115
    ([29, 37], [17]), -- 116
    ([29, 37], [17]), -- 117
    ([59, 113], [41]), -- 118
    ([59, 113], [41]), -- 119
    ([17, 59, 59], [11]), -- 120
    ([11, 19, 59], [7]), -- 121
    ([61, 113], [41]), -- 122
    ([61, 113], [43]), -- 123
    ([41, 113], [37]), -- 124
    ([31, 41, 113], [17]), -- 125
    ([5, 11, 11, 31, 41], [3]), -- 126
    ([127], []), -- 127
    ([127], []) -- 128
  ]

private def certified (n : ℕ) : Bool :=
  let row := rows[n]?.getD ([], [])
  check n row.1 row.2

set_option maxHeartbeats 800000 in
private theorem verified : ∀ i : Fin 129,
    2 ≤ i.val → i.val ≠ 9 → i.val ≠ 10 → i.val ≠ 16 → certified i.val := by
  decide +kernel

/-- Classification of all multisets at all indices from 2 through 128. -/
theorem first (hn : 2 ≤ n) (hmax : n ≤ 128) (he : 0 < e)
    (hl : ∀ u ∈ l, 2 ≤ u ∧ u + 2 ≤ n) :
    n.factorial ^ e = (l.map Nat.factorial).prod ↔ Families n e l := by
  by_cases h : n = 9 ∨ n = 10 ∨ n = 16
  · exact families h he hl
  have hc : certified n := verified ⟨n, by omega⟩ hn
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  exact ⟨fun eq => (check_sound hmax hc he hl eq).elim, ofFamilies⟩

end AllPowers
