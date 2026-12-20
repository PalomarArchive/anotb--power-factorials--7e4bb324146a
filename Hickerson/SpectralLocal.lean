module

public import Hickerson.SpectralGain
public import OAI.NumberTheory.Beal.Cyclic.PrimeSum
public import OAI.NumberTheory.Beal.Cyclic.Local
public import OAI.NumberTheory.Beal.Jets.Peel
public import OAI.NumberTheory.Beal.Numerics

@[expose] public section

/-!
The local clauses come from the published cyclic spectral inequality, with
the hexagonal shape, q = 7/2 and both flags in the active case. The depth
parameter c is chosen separately at each prime and the second parameter
is c−1, including c = 2 at a tame prime of order two.
-/

namespace Hickerson.PairEst

noncomputable section

open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open scoped OAI.NumberTheory.Beal.Cyclic

def q : ℝ := 7 / 2

private def activeScore (p : Nat.Primes) (c : ℝ) (short : Bool) : ℝ :=
  2 * Shape.hex.vf p.val short + Shape.score q (Shape.hex.weightLog short) c (c - 1)

private theorem flag_bound :
    (1588 : ℝ) / 1000 ≤ (exp (-Shape.hex.weightLog true / 2) * sqrt q +
      exp (-Shape.hex.weightLog false / 2) * sqrt q) / 2 := by
  unfold q
  simp only [Shape.weightLog]
  beal_num

private theorem mean_bound (p : Nat.Primes) (c : ℝ) :
    2 * (b p / 2 + lowScore c) ≤ activeScore p c true + activeScore p c false := by
  have h := mul_le_mul_of_nonneg_right flag_bound (Real.sqrt_nonneg ((c - 1) * (2 * c - (c - 1))))
  simp only [activeScore, Shape.score, lowScore, q,
    show Shape.hex.vf p.val true = b p / 2 from rfl,
    show Shape.hex.vf p.val false = 0 from rfl] at *
  rw [show (7 : ℝ) / 2 - 1 = 5 / 2 by norm_num, div_div_eq_mul_div, div_div_eq_mul_div]
  linarith only [h]

private theorem inactive (p : Nat.Primes) {z : PadicAlgCl p.val} {m : ℕ}
    (hm : JExact z ((m : ℝ) / 2) ((m : ℝ) / 2 - D p m)) :
    Shape.hex.Local p q z (-(b p / 2) + min 0 ((m : ℝ) / 6 - D p m)) := by
  refine Shape.Local.inactive hm (by unfold D e; split_ifs <;> norm_num) ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) / 2)]
  simp only [show Shape.hex.vd p.val = b p / 2 from rfl, show Shape.hex.wild p.val = b p from rfl, Shape.n, Nat.cast_ofNat]
  apply le_min
  · exact add_le_of_nonpos_right (min_le_left _ _)
  · exact (add_le_add le_rfl (min_le_right _ _)).trans (le_of_eq (by ring))

private theorem active (p : Nat.Primes) (k : ℕ) (hc : 1 ≤ depth p k)
    (short : Bool) {z : PadicAlgCl p.val}
    (h : JExact (z - Shape.ε short) ((k : ℝ) - e p) ((k : ℝ) - e p - 1)) :
    Shape.hex.Local p q z (activeScore p (depth p k) short) := by
  have hb : 0 ≤ b p := by unfold b; split <;> norm_num
  have hd : depth p k ≤ Shape.hex.depth p.val short ((k : ℝ) - e p) := by
    cases short <;>
      simp only [Shape.depth, depth,
        show Shape.hex.vd p.val = b p / 2 from rfl, show Shape.hex.wild p.val = b p from rfl,
        show Shape.hex.vf p.val true = b p / 2 from rfl, show Shape.hex.vf p.val false = 0 from rfl]
        <;> linarith only [hb]
  refine Shape.Local.active short (depth p k) (depth p k - 1) h.bound ?_ hd
    (sub_le_sub hd le_rfl) (sub_nonneg.mpr hc) (by linarith) le_rfl
  change b p / 2 < (k : ℝ) - e p - b p
  unfold depth at hc
  linarith only [hc]

theorem root_gains (p : Nat.Primes) {z : PadicAlgCl p.val} (m k : ℕ)
    (hx : JExact (z ^ 2) (m : ℝ) ((m : ℝ) - (if m = 0 then 0 else 1)))
    (ht : JExact (z ^ 2 - 1) (k : ℝ) ((k : ℝ) - 1)) :
    ∃ a a', Shape.hex.Local p q z a ∧ Shape.hex.Local p q (-z) a' ∧
      2 * gain p m k ≤ a + a' := by
  have two : VExact p.val (2 : PadicAlgCl p.val) (e p) := VExact.two
  unfold gain
  split
  next hk =>
    have hk' : 2 ≤ k ∧ (p.val = 3 → 3 ≤ k) := by
      unfold cut at hk
      split at hk <;> omega
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk'.1
    have he : e p ≤ 1 := by unfold e; split <;> norm_num
    have hc : 1 ≤ depth p k := by
      by_cases hp : p.val = 3
      · have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk'.2 hp
        norm_num [depth, e, b, hp]
        linarith only [hk3]
      · norm_num [depth, b, hp]
        linarith only [hk2, he]
    have enough := mean_bound p (depth p k)
    rcases ht.peel_sq_one two (by linarith only [hk2, he]) (by linarith only [hk2, he]) with
      ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨_, _, active p k hc true h,
        active p k hc false (by simpa [Shape.ε, sub_eq_add_neg, add_comm] using h.neg), enough⟩
    · rw [add_comm (activeScore _ _ true)] at enough
      exact ⟨_, _, active p k hc false (by simpa [Shape.ε] using h),
        active p k hc true (by simpa [Shape.ε, sub_eq_add_neg, add_comm] using h.neg), enough⟩
  next =>
    have hz : JExact z ((m : ℝ) / 2) ((m : ℝ) / 2 - D p m) := by
      simpa only [Nat.cast_ofNat, D, ← sub_add_eq_sub_sub] using
        hx.of_pow (b := e p) (by simpa using two)
    exact ⟨_, _, inactive p hz, inactive p hz.neg, by rw [two_mul]⟩

end

end Hickerson.PairEst
