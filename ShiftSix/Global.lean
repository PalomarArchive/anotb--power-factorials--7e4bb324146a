module

public import ShiftSix.Sums
public import ShiftSix.Places
public import ShiftSix.Infinity
public import OAI.NumberTheory.Beal.Cyclic.Shape

@[expose] public section

/-! # Application of the cyclic height inequality to the six shifts -/

namespace Hickerson.Six

noncomputable section
set_option autoImplicit false

open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open scoped OAI.NumberTheory.Beal.Cyclic

private theorem budget_floor {n : ℕ} (h : 10 ≤ log n) :
    9 + primeSum cap ≤ 2 * log n + log 16 := by
  rw [sum_cap.eq]
  have c : (9 : ℝ) + (4 * log 2 + 3 * log 3 + 2 * log 5) ≤ 2 * 10 + log 16 := by
    beal_num
  linarith only [h, c]

private theorem rounding :
    log 16 + Shape.hex.delta + max 0 (log 6 + budget (7 / 2)) +
      (117 / 100 * log 2 + 126 / 100 * log 3 + 82 / 100 * log 5) ≤ 8 := by
  simp [Shape.delta, Shape.e, budget]
  beal_num

/-- A single application to both signs suffices for the six offsets. -/
theorem bound_of_global (g : Global Shape.Local) {z n : ℕ} (hz : 30 < z)
    (hn : z + 30 ≤ n) (h : 10 ≤ log n) :
    47 / 100 * log (F z) ≤ 2 * log n + 8 + 47 / 100 * largeLog (F z) := by
  obtain ⟨ω,hw⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : Qbar) (show 0 < 2 by decide)
  obtain ⟨w,hw'⟩ := Shape.hex.exists_root Qbar
  obtain ⟨R,stable,avoid,mem,card⟩ := envelope hz ω hw w
  have est := g Shape.hex w R (row z ω) (fun _ => Q z ω ^ 3) (7/2)
    (2 * log n + log 16) (gain z) cap hw' stable avoid mem
    (by norm_num) (sum_gain hz).fin sum_cap.fin
    (infinity hz hn ω hw) (places hz ω hw) (budget_floor h)
  have cpos : 0 < R.card := Finset.card_pos.mpr ⟨_, mem true⟩
  have hcard : (R.card : ℝ) ≤ 4 := by exact_mod_cast card
  have small : log ((Shape.hex.n : ℝ) * R.card / 2) ≤ log 6 := by
    refine log_le_log (by have := Shape.hex.n_pos; positivity) ?_
    simp only [Shape.n, Nat.cast_ofNat]
    linarith only [hcard]
  have cr := max_le_max (le_refl (0 : ℝ)) (add_le_add_left small (budget (7 / 2)))
  rw [(sum_gain hz).eq] at est
  linarith only [est, rounding, cr]

end

end Hickerson.Six
