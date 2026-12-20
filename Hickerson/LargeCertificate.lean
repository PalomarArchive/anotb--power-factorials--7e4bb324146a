module

public import Mathlib.Data.Nat.ModEq

@[expose] public section

/-!
A short certificate that a simultaneous system of restricted remainders
has no solution below a given upper bound. D need not be a least common
multiple. Each coefficient only needs to annihilate its modulus modulo D.
-/

namespace Hickerson.Large

/-- The gaps between successive weights exceed the full contribution of
the smaller weights. With two allowed residues, only the gap from zero
is required because all differences from the reference have the same sign. -/
def separated (d gap : ℕ) : List ℕ → Bool
  | [] => true
  | a :: as => (decide (gap + (if d = 2 then 0 else as.sum * (d - 1)) < a))
      && separated d gap as

private theorem gap_step {d g a s y r t : ℕ}
    (hr : r < d) (ht : t < d)
    (ha : g + (if d = 2 then 0 else s * (d - 1)) < a)
    (hy : y ≤ s * (d - 1))
    (hg : y = s * r ∨ y + g < s * r ∨ s * r + g < y) :
    a * t + y = (a + s) * r ∨ a * t + y + g < (a + s) * r ∨
      (a + s) * r + g < a * t + y := by
  rw [Nat.add_mul]
  rcases lt_trichotomy r t with h | h | h
  · right; right
    have hm : a * r + a ≤ a * t := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left a h
    by_cases hd : d = 2
    · have hr0 : r = 0 := by omega
      simp only [hd, ↓reduceIte, Nat.add_zero] at ha
      simp only [hr0, Nat.mul_zero] at hm ⊢
      omega
    · simp only [hd, ↓reduceIte] at ha
      have hu := Nat.mul_le_mul_left s (show r ≤ d - 1 by omega)
      omega
  · subst t; omega
  · right; left
    have hm : a * t + a ≤ a * r := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left a h
    by_cases hd : d = 2
    · have hr1 : r = 1 := by omega
      simp only [hd, ↓reduceIte, Nat.add_zero] at ha
      rw [hd, show 2 - 1 = (1 : ℕ) from rfl, Nat.mul_one] at hy
      simp only [hr1, Nat.mul_one] at hm ⊢
      omega
    · simp only [hd, ↓reduceIte] at ha
      omega

/-- Weight the allowed residues and compare with a fixed reference residue. -/
private theorem weighted {D n d r g : ℕ} {as : List ℕ}
    (hr : r < d) (hs : separated d g as = true)
    (hc : ∀ a ∈ as, ∃ t < d, a * n ≡ a * t [MOD D]) :
    ∃ y, as.sum * n ≡ y [MOD D] ∧ y ≤ as.sum * (d - 1) ∧
      (y = as.sum * r ∨ y + g < as.sum * r ∨ as.sum * r + g < y) := by
  induction as with
  | nil => exact ⟨0, by simp [Nat.ModEq], by simp, Or.inl (by simp)⟩
  | cons a as ih =>
    simp only [separated, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨t, ht, he⟩ := hc a (by simp)
    obtain ⟨y, hm, hy, hg⟩ := ih hs.2 (fun x hx => hc x (by simp [hx]))
    rw [List.sum_cons]
    refine ⟨a * t + y, ?_, ?_, gap_step hr ht hs.1 hy hg⟩
    · rw [Nat.add_mul]
      exact he.add hm
    · rw [Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left a (by omega)) hy

/-- A positive reference coefficient exceeding the sum S of the other
weights by k forces the weighted gap to equal k times a nonzero integer
strictly less than N. The separation and size inequalities forbid that gap. -/
theorem no_residues {D n N d r Y : ℕ} {as : List ℕ}
    (hn : n < N) (hr : r < d) (hrn : r < n) (href : Y * n ≡ Y * r [MOD D])
    (hpos : as.sum < Y) (hsize : as.sum * (d - 1) + (Y - as.sum) * N < D)
    (hgap : separated d ((Y - as.sum) * N) as = true)
    (hc : ∀ a ∈ as, ∃ t < d, a * n ≡ a * t [MOD D]) : False := by
  obtain ⟨y, hm, hy, hg⟩ := weighted hr hgap hc
  let k := Y - as.sum
  have hk : 0 < k := Nat.sub_pos_of_lt hpos
  have hkn := Nat.mul_lt_mul_of_pos_left hn hk
  have hkr := Nat.mul_lt_mul_of_pos_left hrn hk
  have hur := Nat.mul_le_mul_left as.sum (show r ≤ d - 1 by omega)
  have hY : Y = as.sum + k := by unfold k; omega
  rw [hY, Nat.add_mul, Nat.add_mul] at href
  have hmod : y + k * n ≡ as.sum * r + k * r [MOD D] := (hm.symm.add_right _).trans href
  change as.sum * (d - 1) + k * N < D at hsize
  change y = as.sum * r ∨ y + k * N < as.sum * r ∨ as.sum * r + k * N < y at hg
  unfold Nat.ModEq at hmod
  rw [Nat.mod_eq_of_lt (show y + k * n < D by omega),
    Nat.mod_eq_of_lt (show as.sum * r + k * r < D by omega)] at hmod
  omega

end Hickerson.Large
