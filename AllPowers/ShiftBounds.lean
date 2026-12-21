module

public import OAI.NumberTheory.Beal.Cyclic.Local
public import OAI.NumberTheory.Beal.Jets.Peel
public import OAI.NumberTheory.Beal.Numerics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
Local estimates for Appendices J and K.
The inputs are the jet estimates, not the cubic factorization or the global height bound.
Built against openai/math at d8a83e95f2784780115951f4e26343f0de305676.
-/

namespace Hickerson.ShiftBounds
noncomputable section
set_option autoImplicit false

open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open scoped OAI.NumberTheory.Beal.Cyclic

def e (p : Nat.Primes) : ℝ := if p.val = 2 then 1 else 0
def η (p : Nat.Primes) : ℝ := if p.val = 3 then 1 else 0

private def score (p : Nat.Primes) (d : ℝ) (s : Bool) : ℝ :=
  2 * Shape.hex.vf p.val s + Shape.score (7 / 2) (Shape.hex.weightLog s) d d

private theorem coefficient :
    (1588 : ℝ) / 1000 ≤ (exp (-Shape.hex.weightLog true / 2) * sqrt (7 / 2) +
      exp (-Shape.hex.weightLog false / 2) * sqrt (7 / 2)) / 2 := by
  simp only [Shape.weightLog]
  beal_num

private theorem mean (p : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) :
    2 * (η p / 2 + 294 / 625 * d) ≤ score p d true + score p d false := by
  have h := mul_le_mul_of_nonneg_right coefficient hd
  simp only [score, Shape.score, show 2 * d - d = d by ring, Real.sqrt_mul_self hd,
    show Shape.hex.vf p.val true = η p / 2 from rfl,
    show Shape.hex.vf p.val false = 0 from rfl]
  rw [show (7 : ℝ) / 2 - 1 = 5 / 2 by norm_num, div_div_eq_mul_div, div_div_eq_mul_div]
  linarith only [h]

private theorem sign (p : Nat.Primes) (s : Bool) {u : ℝ} {z : PadicAlgCl p.val}
    (h : JExact (z - Shape.ε s) u (u - 1)) (hc : 1 ≤ u - 3 / 2 * η p) :
    Shape.hex.Local p (7 / 2) z (score p (u - 3 / 2 * η p - 1) s) := by
  have hb : 0 ≤ η p := by unfold η; split <;> norm_num
  have hd : u - 3 / 2 * η p ≤ Shape.hex.depth p.val s u := by
    cases s <;>
      simp only [Shape.depth, show Shape.hex.vd p.val = η p / 2 from rfl,
        show Shape.hex.wild p.val = η p from rfl,
        show Shape.hex.vf p.val true = η p / 2 from rfl, show Shape.hex.vf p.val false = 0 from rfl]
        <;> linarith only [hb]
  refine Shape.Local.active s (u - 3 / 2 * η p - 1) (u - 3 / 2 * η p - 1)
    h.bound ?_ (by linarith only [hd]) (sub_le_sub hd le_rfl) (sub_nonneg.mpr hc) le_rfl le_rfl
  change η p / 2 < u - η p
  linarith only [hc]

/-- Every real depth c ≥ 1, including c = 1, via active parameters (c−1,c−1). -/
theorem six_shift (p : Nat.Primes) {z : PadicAlgCl p.val} {m : ℝ}
    (ht : JExact (z ^ 2 - 1) m (m - 1))
    (hc : 1 ≤ m - e p - 3 / 2 * η p) :
    ∃ a b : ℝ, Shape.hex.Local p (7 / 2) z a ∧ Shape.hex.Local p (7 / 2) (-z) b ∧
      2 * (η p / 2 + 294 / 625 * (m - e p - 3 / 2 * η p - 1)) ≤ a + b := by
  have ht2 : VExact p.val (2 : PadicAlgCl p.val) (e p) := VExact.two
  have hb : 0 ≤ η p := by unfold η; split <;> norm_num
  have he : e p ≤ 1 := ht2.two_le
  have enough := mean p (sub_nonneg.mpr hc)
  rcases ht.peel_sq_one ht2 (by linarith only [hc, hb]) (by linarith only [hc, hb, he]) with
    ⟨h, _⟩ | ⟨h, _⟩
  · exact ⟨_, _, sign p true h hc,
      sign p false (by simpa [Shape.ε, sub_eq_add_neg, add_comm] using h.neg) hc, enough⟩
  · rw [add_comm (score _ _ true)] at enough
    exact ⟨_, _, sign p false (by simpa [Shape.ε] using h) hc,
      sign p true (by simpa [Shape.ε, sub_eq_add_neg, add_comm] using h.neg) hc, enough⟩

/-- The half-integral borderline at 3 with minimum term 3.
The sum of the two local gains is at least 1, before adding the minimum. -/
theorem borderline (p : Nat.Primes) (hp : p.val = 3) {z : PadicAlgCl p.val}
    (ht : JExact (z ^ 2 - 1) (5 / 2) (3 / 2)) :
    ∃ a b : ℝ, Shape.hex.Local p (7 / 2) z a ∧ Shape.hex.Local p (7 / 2) (-z) b ∧
      7 / 2 ≤ (a + b) / 2 + 3 := by
  have ht' : JExact (z ^ 2 - 1) (5 / 2) (5 / 2 - 1) := by norm_num; exact ht
  obtain ⟨a, b, ha, hb, h⟩ := six_shift p ht' (by norm_num [e, η, hp])
  norm_num [e, η, hp] at h
  exact ⟨a, b, ha, hb, by linarith only [h]⟩

/-- Independent check of the light clause used in the original version at p=3. -/
theorem light_three (p : Nat.Primes) (hp : p.val = 3) (s : Bool) {z : PadicAlgCl p.val}
    (h : JExact (z - Shape.ε s) (5 / 2) (5 / 2 - 1)) :
    Shape.hex.Local p (7 / 2) z (if s then 1 else 0) := by
  refine Shape.Local.light s h.bound ?_ ?_
  · norm_num [Shape.vd, Shape.wild, Shape.n, hp]
  · cases s <;> norm_num [Shape.depth, Shape.vf, Shape.vd, Shape.wild, Shape.n, hp, min_def]

/-- A unit numerator divided by a denominator of real valuation l ≥ 0.
In particular the squared ratio may have negative valuation. -/
theorem denominator (p : Nat.Primes) {z a b : PadicAlgCl p.val} {l : ℝ} (hl : 0 ≤ l)
    (ha : JExact a 0 0) (hb : JExact b l (l - 1)) (hz : z ^ 2 = a / b) :
    Shape.hex.Local p (7 / 2) z (-(η p / 2) - max 0 (1 + e p - l / 6)) := by
  have ht := (ha.mono (show (0 : ℝ) - 1 ≤ 0 by norm_num)).div_loss hb
  rw [← hz, zero_sub] at ht
  have ht2 : VExact p.val (2 : PadicAlgCl p.val) (e p) := VExact.two
  have hv : JExact z (-l / 2) (-l / 2 - (1 + e p)) := by
    simpa only [Nat.cast_ofNat, ← sub_add_eq_sub_sub] using
      ht.of_pow (b := e p) (by simpa using ht2)
  have he : 0 ≤ e p := by unfold e; split <;> norm_num
  refine Shape.Local.inactive hv (by linarith only [he]) ?_
  rw [abs_of_nonpos (by linarith only [hl] : -l / 2 ≤ 0)]
  simp only [show Shape.hex.vd p.val = η p / 2 from rfl,
    show Shape.hex.wild p.val = η p from rfl, Shape.n, Nat.cast_ofNat]
  exact le_min (by linarith only [le_max_left (0 : ℝ) (1 + e p - l / 6)])
    (by linarith only [le_max_right (0 : ℝ) (1 + e p - l / 6)])

end
end Hickerson.ShiftBounds

#print axioms Hickerson.ShiftBounds.six_shift
#print axioms Hickerson.ShiftBounds.borderline
#print axioms Hickerson.ShiftBounds.light_three
#print axioms Hickerson.ShiftBounds.denominator
