module

public import Separated.Primitive
public import AllPowers.First

@[expose] public section

/-! # Separated products with all left arguments at most 128

For each possible minimum n of the left arguments, use a difference of
two sums of prime orders. It is nonpositive on the permitted right
factorials and nonnegative on every permitted left factorial. A positive
contribution by even one left argument contradicts equality of products.
The argument allows arbitrary multiplicities on both sides. -/

namespace Separated

open AllPowers Finset

private theorem facProd_ne (s : Multiset ℕ) : facProd s ≠ 0 := by
  have h : 0 < facProd s := by
    apply Multiset.prod_pos
    intro a ha
    obtain ⟨u, _, rfl⟩ := Multiset.mem_map.mp ha
    exact Nat.factorial_pos _
  exact h.ne'

private theorem charge_cons (ps : List ℕ) (x : ℕ) (s : Multiset ℕ) :
    charge ps (facProd (x ::ₘ s)) = charge ps x.factorial + charge ps (facProd s) := by
  have h : facProd (x ::ₘ s) = x.factorial * facProd s := by simp [facProd]
  rw [h, charge_mul ps (Nat.factorial_ne_zero x) (facProd_ne s)]

private theorem charges_le (a b : List ℕ) (s : Multiset ℕ)
    (h : ∀ x ∈ s, charge a x.factorial ≤ charge b x.factorial) :
    charge a (facProd s) ≤ charge b (facProd s) := by
  induction s using Multiset.induction_on with
  | empty => simp [facProd, charge]
  | cons u s ih =>
    rw [charge_cons, charge_cons]
    exact Nat.add_le_add (h _ (Multiset.mem_cons_self ..))
      (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

/-- Each individual left factor must pay zero extra cost. -/
private theorem no_excess {s : Sides} (h : IsIdentity s)
    (a b : List ℕ) (extra : ℕ → ℕ)
    (hl : ∀ x ∈ s.1, charge b x.factorial + extra x ≤ charge a x.factorial)
    (hr : ∀ y ∈ s.2, charge a y.factorial ≤ charge b y.factorial) :
    ∀ x ∈ s.1, extra x = 0 := by
  intro x hx
  obtain ⟨r, he⟩ := Multiset.exists_cons_of_mem hx
  have hrest : charge b (facProd r) ≤ charge a (facProd r) := by
    apply charges_le
    intro y hy
    have hy' : y ∈ s.1 := by rw [he]; exact Multiset.mem_cons_of_mem hy
    exact le_trans (Nat.le_add_right _ _) (hl y hy')
  have hall := charges_le a b s.2 hr
  rw [← h.eq, he, charge_cons, charge_cons] at hall
  have hx' := hl x hx
  omega

/- Seven Legendre quotients suffice, including the value 2^7. -/
private def order7 (p u : ℕ) : ℕ :=
  u/p + u/p^2 + u/p^3 + u/p^4 + u/p^5 + u/p^6 + u/p^7

private def total (ps : List ℕ) (u : ℕ) : ℕ :=
  (ps.map fun p => order7 p u).sum

private def primeList (ps : List ℕ) : Bool := ps.all fun p => decide p.Prime

private theorem order7_eq {p u : ℕ} (hp : p.Prime) (hu : u ≤ 128) :
    u.factorial.factorization p = order7 p u := by
  have ht : u < p^8 := lt_of_lt_of_le (show u < 2^8 by omega)
    (Nat.pow_le_pow_left hp.two_le 8)
  rw [Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow' (by decide) ht),
    show Ico 1 8 = ({1,2,3,4,5,6,7} : Finset ℕ) by decide]
  simp [order7, add_assoc]

private theorem total_eq {ps : List ℕ} {u : ℕ} (h : primeList ps) (hu : u ≤ 128) :
    charge ps u.factorial = total ps u := by
  have hs := List.all_eq_true.mp h
  unfold charge total
  exact congrArg List.sum (List.map_congr_left fun p hp =>
    order7_eq (of_decide_eq_true (hs p hp)) hu)

/-- The exceptional left indices depend only on which side of 10 contains the minimum. -/
private def extra (n x : ℕ) : ℕ :=
  if n ≤ 10 then (if x = 9 ∨ x = 10 then 0 else 1) else (if x = 16 then 0 else 1)

private def check (n : ℕ) (a b : List ℕ) : Bool :=
  primeList a && primeList b &&
    ((List.range (n-1)).all fun y => decide (total a y ≤ total b y)) &&
    ((List.range (129-n)).all fun i => decide (total b (n+i) + extra n (n+i) ≤ total a (n+i)))

private theorem check_sound {s : Sides} (h : IsIdentity s) (hmax : ∀ x ∈ s.1, x ≤ 128)
    {n : ℕ} (hn : n ∈ s.1) (hmin : ∀ x ∈ s.1, n ≤ x)
    {a b : List ℕ} (hc : check n a b) : ∀ x ∈ s.1, extra n x = 0 := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at hc
  obtain ⟨⟨⟨ha, hb⟩, hr⟩, hl⟩ := hc
  apply no_excess h a b
  · intro x hx
    have h₁ := hmin x hx
    have h₂ := hmax x hx
    rw [total_eq ha h₂, total_eq hb h₂]
    have hx' := hl (x-n) (by omega)
    rwa [Nat.add_sub_of_le h₁] at hx'
  · intro y hy
    have h₁ := h.gap n hn y hy
    have h₂ := hmax n hn
    rw [total_eq ha (by omega : y ≤ 128), total_eq hb (by omega : y ≤ 128)]
    exact hr y (by omega)

/-- Row n is a pair of lists of primes. Repetitions give integer coefficients. -/
private def rows : List (List ℕ × List ℕ) :=
  [
    ([], []), -- 0
    ([], []), -- 1
    ([], []), -- 2
    ([], []), -- 3
    ([3], []), -- 4
    ([5], []), -- 5
    ([5], []), -- 6
    ([7], []), -- 7
    ([7], []), -- 8
    ([11], []), -- 9
    ([11], []), -- 10
    ([11], []), -- 11
    ([11], []), -- 12
    ([13], []), -- 13
    ([13], []), -- 14
    ([5, 7, 13, 13, 17, 17], [3]), -- 15
    ([17], []), -- 16
    ([17], []), -- 17
    ([17], []), -- 18
    ([19], []), -- 19
    ([19], []), -- 20
    ([5, 7, 11, 19, 19, 23], [3]), -- 21
    ([11, 11, 19, 23, 23, 23], [5]), -- 22
    ([11, 11, 19, 23, 23, 23], [5]), -- 23
    ([23], []), -- 24
    ([5, 13, 13, 13, 19, 23, 29, 29], [3]), -- 25
    ([5, 13, 13, 13, 19, 23, 29, 29], [3]), -- 26
    ([13, 23, 29], [11]), -- 27
    ([3, 5, 7, 19, 23, 23, 29, 29, 29, 29], [2]), -- 28
    ([29], []), -- 29
    ([29], []), -- 30
    ([31], []), -- 31
    ([31], []), -- 32
    ([11, 17, 31, 37, 47], [7]), -- 33
    ([11, 17, 31, 37, 47], [7]), -- 34
    ([17, 31, 37], [13]), -- 35
    ([3, 7, 11, 11, 17, 17, 17, 31, 37, 37, 37, 47], [2]), -- 36
    ([37], []), -- 37
    ([37], []), -- 38
    ([19, 37, 41], [17]), -- 39
    ([13, 37, 41], [11]), -- 40
    ([41], []), -- 41
    ([41], []), -- 42
    ([43], []), -- 43
    ([43], []), -- 44
    ([11, 19, 43, 47, 47], [7]), -- 45
    ([23, 43, 47], [19]), -- 46
    ([23, 43, 47], [19]), -- 47
    ([47], []), -- 48
    ([5, 7, 17, 37, 37, 47, 53], [3]), -- 49
    ([5, 7, 17, 37, 37, 47, 53], [3]), -- 50
    ([17, 23, 53, 53], [11]), -- 51
    ([17, 23, 53, 53], [11]), -- 52
    ([53], []), -- 53
    ([53], []), -- 54
    ([11, 11, 29, 53, 53, 53, 59, 59], [5]), -- 55
    ([11, 11, 29, 53, 53, 53, 59, 59], [5]), -- 56
    ([19, 53, 59], [17]), -- 57
    ([19, 53, 59], [17]), -- 58
    ([59], []), -- 59
    ([59], []), -- 60
    ([61], []), -- 61
    ([61], []), -- 62
    ([31, 61, 67], [29]), -- 63
    ([7, 13, 13, 17, 17, 23, 61, 61, 61, 67, 67], [5, 5]), -- 64
    ([13, 13, 23, 29, 61, 61, 67, 67], [5]), -- 65
    ([13, 13, 23, 29, 61, 61, 67, 67], [5]), -- 66
    ([67], []), -- 67
    ([67], []), -- 68
    ([23, 67, 71, 107], [19]), -- 69
    ([23, 67, 71, 107], [19]), -- 70
    ([71], []), -- 71
    ([71], []), -- 72
    ([73], []), -- 73
    ([73], []), -- 74
    ([37, 73, 79], [31]), -- 75
    ([19, 73, 79], [17]), -- 76
    ([19, 73, 79], [17]), -- 77
    ([11, 13, 19, 59, 73, 79, 83], [5]), -- 78
    ([11, 13, 19, 59, 73, 79, 83], [5]), -- 79
    ([79], []), -- 80
    ([3, 5, 7, 23, 41, 79, 79, 79, 79, 83, 83, 83, 97], [2]), -- 81
    ([3, 5, 7, 23, 41, 79, 79, 79, 79, 83, 83, 83, 97], [2]), -- 82
    ([83], []), -- 83
    ([83], []), -- 84
    ([17, 53, 83, 89], [13]), -- 85
    ([17, 53, 83, 89], [13]), -- 86
    ([43, 83, 101], [41]), -- 87
    ([29, 73, 89, 101], [23]), -- 88
    ([89], []), -- 89
    ([89], []), -- 90
    ([13, 83, 89, 97, 97], [11]), -- 91
    ([13, 83, 89, 97, 97], [11]), -- 92
    ([31, 89, 97], [29]), -- 93
    ([31, 89, 97], [29]), -- 94
    ([47, 89], [43]), -- 95
    ([19, 89, 97], [17]), -- 96
    ([97], []), -- 97
    ([97], []), -- 98
    ([7, 11, 29, 53, 97, 97, 97, 103], [5, 13]), -- 99
    ([5, 11, 17, 19, 47, 53, 89, 89, 97, 107, 107], [3]), -- 100
    ([5, 11, 17, 19, 47, 53, 89, 89, 97, 107, 107], [3]), -- 101
    ([101], []), -- 102
    ([103], []), -- 103
    ([103], []), -- 104
    ([13, 103, 103, 107, 107], [11]), -- 105
    ([53, 103], [43]), -- 106
    ([53, 103], [43]), -- 107
    ([107], []), -- 108
    ([109], []), -- 109
    ([109], []), -- 110
    ([37, 109, 113], [29]), -- 111
    ([37, 109, 113], [29]), -- 112
    ([113], []), -- 113
    ([113], []), -- 114
    ([23, 29, 109], [13]), -- 115
    ([23, 29, 109], [13]), -- 116
    ([29, 59, 113, 113], [17]), -- 117
    ([59, 109], [53]), -- 118
    ([59, 109], [53]), -- 119
    ([17, 59, 109], [13]), -- 120
    ([11, 19, 61, 101], [7]), -- 121
    ([11, 19, 61, 101], [7]), -- 122
    ([61, 109], [53]), -- 123
    ([41, 113], [37]), -- 124
    ([31, 61, 103], [19]), -- 125
    ([5, 11, 11, 31, 41], [3]), -- 126
    ([127], []), -- 127
    ([127], []) -- 128
  ]

private def certified (n : ℕ) : Bool :=
  let row := rows[n]?.getD ([], [])
  check n row.1 row.2

/- Check bounded batches separately to keep kernel reduction memory small. -/
private theorem checked4 : ∀ i : Fin 16, certified (4 + i.val) := by
  decide +kernel

private theorem checked20 : ∀ i : Fin 16, certified (20 + i.val) := by
  decide +kernel

private theorem checked36 : ∀ i : Fin 16, certified (36 + i.val) := by
  decide +kernel

private theorem checked52 : ∀ i : Fin 16, certified (52 + i.val) := by
  decide +kernel

private theorem checked68 : ∀ i : Fin 16, certified (68 + i.val) := by
  decide +kernel

private theorem checked84 : ∀ i : Fin 16, certified (84 + i.val) := by
  decide +kernel

private theorem checked100 : ∀ i : Fin 16, certified (100 + i.val) := by
  decide +kernel

private theorem checked116 : ∀ i : Fin 13, certified (116 + i.val) := by
  decide +kernel

private theorem within {b size n : ℕ}
    (h : ∀ i : Fin size, certified (b + i.val)) (hl : b ≤ n) (hu : n < b + size) :
    certified n := by
  have hc : certified (b + (n - b)) := h ⟨n-b, by omega⟩
  rwa [Nat.add_sub_of_le hl] at hc

private theorem verified {n : ℕ} (hl : 4 ≤ n) (hu : n ≤ 128) : certified n := by
  by_cases h4 : n < 20
  · exact within checked4 (by omega) (by omega)
  by_cases h20 : n < 36
  · exact within checked20 (by omega) (by omega)
  by_cases h36 : n < 52
  · exact within checked36 (by omega) (by omega)
  by_cases h52 : n < 68
  · exact within checked52 (by omega) (by omega)
  by_cases h68 : n < 84
  · exact within checked68 (by omega) (by omega)
  by_cases h84 : n < 100
  · exact within checked84 (by omega) (by omega)
  by_cases h100 : n < 116
  · exact within checked100 (by omega) (by omega)
  exact within checked116 (by omega) (by omega)

/-- The only mixed left family through 128 is supported on 9 and 10. -/
theorem small_range (s : Sides) (h : IsIdentity s) (hmax : ∀ x ∈ s.1, x ≤ 128) :
    (∀ x ∈ s.1, x = 9 ∨ x = 10) ∨ (∀ x ∈ s.1, x = 16) := by
  have hne := Multiset.exists_mem_of_ne_zero h.left
  let n := Nat.find hne
  have hn : n ∈ s.1 := Nat.find_spec hne
  have hmin : ∀ x ∈ s.1, n ≤ x := fun _ hx => Nat.find_min' hne hx
  obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero h.right
  have hn₀ : 4 ≤ n := by
    have h₁ := h.low y hy
    have h₂ := h.gap n hn y hy
    omega
  have hn₁ := hmax n hn
  let row := rows[n]?.getD ([], [])
  have hc : check n row.1 row.2 := verified hn₀ hn₁
  have he := check_sound h hmax hn hmin hc
  by_cases hsmall : n ≤ 10
  · left
    intro x hx
    by_contra hbad
    have hzero := he x hx
    rw [extra, ite_eq_left hsmall, ite_eq_right hbad] at hzero
    contradiction
  · right
    intro x hx
    simpa [extra, hsmall] using he x hx

end Separated
