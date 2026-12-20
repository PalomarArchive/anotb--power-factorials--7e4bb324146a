module

public import Power373.Uniform
public import Hickerson.Spectral
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

/-! # Finiteness for all powers without a multiplicity hypothesis

The list may have arbitrary repetitions in any order. The cutoffs are
uniform both in the exponent and in the number of factors. In particular,
the largest index need not occur as often as the exponent.
-/

noncomputable section
open Real Filter
namespace Power373

/-- All admissible indices across every positive exponent, with no ordering
or multiplicity condition on the list. -/
def indices : Set ℕ :=
  {n | 2 ≤ n ∧ ∃ e : ℕ, 0 < e ∧ ∃ l : List ℕ, (∀ u ∈ l, 2 ≤ u ∧ u + 2 ≤ n) ∧
    n.factorial ^ e = (l.map Nat.factorial).prod}

theorem exclude (n : ℕ) (hn : 4 ≤ n) (hh : (10 : ℝ)^100 ≤ log (log n))
    (e : ℕ) (he : 0 < e) (l : List ℕ) (hl : ∀ u ∈ l, 2 ≤ u ∧ u + 2 ≤ n) :
    n.factorial ^ e ≠ (l.map Nat.factorial).prod :=
  exclude_of_pair Hickerson.pair (big_of_log hn hh) he l hl

theorem eventually_exclude :
    ∀ᶠ n : ℕ in atTop, ∀ e : ℕ, 0 < e → ∀ l : List ℕ,
      (∀ u ∈ l, 2 ≤ u ∧ u + 2 ≤ n) → n.factorial ^ e ≠ (l.map Nat.factorial).prod := by
  filter_upwards [eventually_big] with n h
  exact fun _ he l hl => exclude_of_pair Hickerson.pair h he l hl

theorem finite_indices : indices.Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp eventually_exclude
  apply (Finset.range N).finite_toSet.subset
  rintro n ⟨_, e, he, l, hl, eq⟩
  exact Finset.mem_range.mpr (lt_of_not_ge fun hge => hN n hge e he l hl eq)

end Power373
