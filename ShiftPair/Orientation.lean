module

public import ShiftPair.Places
public import Hickerson.SpectralGlobal

@[expose] public section

/-! One global application to the signed squared ratio t / d. -/

namespace Hickerson.ShiftPair
noncomputable section
set_option autoImplicit false

open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Hickerson.PairEst
open scoped OAI.NumberTheory.Beal.Cyclic

/-- The complex-place bound A_N in Appendix J, with C = |U−V|. -/
def height (N C : ℕ) : ℝ :=
  max 9 (log ((N : ℝ) ^ (1 / 3 : ℝ) + (C : ℝ) ^ (1 / 3 : ℝ)))

/-- The constant Γ for two signs and their inverses at q = 7/2. -/
def spectralConstant : ℝ :=
  log 3 / 2 + max 0 (log 6 + (24 / 5 * log (7 / 2) - 2 * log (5 / 2) - 4.83))

theorem spectralConstant_eq :
    spectralConstant = Shape.hex.delta + max 0 (log 6 + Cyclic.budget q) := by
  have hq : Cyclic.budget q = 24 / 5 * log (7 / 2) - 2 * log (5 / 2) - 4.83 := by
    rw [Cyclic.budget, q, show (7 : ℝ) / 2 - 1 = 5 / 2 by norm_num]
    ring
  rw [spectralConstant, Shape.delta,
    show 4 - (Shape.hex.e : ℝ) ^ 2 = 3 by norm_num [Shape.e], log_sqrt (by norm_num), hq]

private theorem envelope {t d : ℤ} (ht : t ≠ 0) (hd : d ≠ 0) (htd : t ≠ d)
    {r c : Qbar} (hr : r ^ 2 = (t : Qbar)) (hc : c ^ 2 = (d : Qbar)) (w : Qbar) :
    ∃ R : Finset Qbar, inverseStable w R ∧
      (∀ z ∈ R, z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1) ∧
      (∀ i, rowX r i / c ∈ R) ∧ R.card ≤ 4 := by
  classical
  let S : Finset Qbar := {r / c, -(r / c)}
  have mem (z : Qbar) : z ∈ S ↔ z ^ 2 = (t : Qbar) / d := by
    rw [← hr, ← hc, ← div_pow, sq_eq_sq_iff_eq_or_eq_neg]
    simp [S]
  have ok (z : Qbar) (hz : z ∈ S) : z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1 := by
    have hd0 : (d : Qbar) ≠ 0 := by exact_mod_cast hd
    have ht0 : (t : Qbar) / d ≠ 0 := div_ne_zero (by exact_mod_cast ht) hd0
    have ht1 : (t : Qbar) / d ≠ 1 := by
      rw [Ne, div_eq_one_iff_eq hd0]
      exact_mod_cast htd
    have hz' := ((mem z).mp hz).symm
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
    · exact ht0 (by simpa using hz')
    · exact ht1 (by simpa using hz')
    · exact ht1 (by simpa using hz')
  refine ⟨S ∪ S.image Inv.inv, ?_, ?_, ?_, ?_⟩
  · intro z hz σ
    have mapped (x : Qbar) (hx : x ∈ S) : σ x ∈ S := by
      rw [mem, ← map_pow, (mem x).mp hx, map_div₀, map_intCast, map_intCast]
    simp only [Finset.mem_union, Finset.mem_image] at hz ⊢
    rcases hz with h | ⟨x, hx, rfl⟩
    · exact ⟨fun _ => .inl (mapped _ h), fun _ => .inr ⟨_, mapped _ h, rfl⟩⟩
    · rw [map_inv₀, inv_inv]
      exact ⟨fun _ => .inr ⟨_, mapped _ hx, rfl⟩, fun _ => .inl (mapped _ hx)⟩
  · intro z hz
    simp only [Finset.mem_union, Finset.mem_image] at hz
    rcases hz with h | ⟨x, hx, rfl⟩
    · exact ok z h
    · simpa [inv_eq_iff_eq_inv] using ok x hx
  · intro i
    refine Finset.mem_union_left _ ((mem _).mpr ?_)
    rw [div_pow, row_sq hr, hc]
  · have hs : S.card ≤ 2 := Finset.card_le_two
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hs (Finset.card_image_le.trans hs))

private theorem infinity {t d : ℤ} {r c : Qbar} (hr : r ^ 2 = (t : Qbar))
    (hc : c ^ 2 = (d : Qbar)) (i : Bool) (σ : Qbar →+* ℂ) :
    log (‖σ (rowX r i)‖ ^ ((2 : ℝ) / Shape.hex.n) + ‖σ c‖ ^ ((2 : ℝ) / Shape.hex.n)) ≤
      height t.natAbs d.natAbs := by
  have hn : ‖σ (rowX r i)‖ ^ 2 = (t.natAbs : ℝ) := by
    rw [← norm_pow, ← map_pow, row_sq hr]
    simp
  have hd : ‖σ c‖ ^ 2 = (d.natAbs : ℝ) := by
    rw [← norm_pow, ← map_pow, hc]
    simp
  simp only [Shape.n, Nat.cast_ofNat]
  rw [show (2 : ℝ) / 3 = ((2 : ℕ) : ℝ) * (1 / 3) by norm_num,
    rpow_natCast_mul (norm_nonneg _), hn, rpow_natCast_mul (norm_nonneg _), hd]
  exact le_max_right _ _

/-- Sum the local lower bound, adding back the one copy of log |d| paid at finite places. -/
theorem orientation (global : Global Shape.Local) {t s d : ℤ}
    (ht : t ≠ 0) (hs : s ≠ 0) (hd : d ≠ 0)
    (hsub : t - d = s) (hcop : Nat.Coprime t.natAbs s.natAbs) :
    primeSum (baseGain t.natAbs s.natAbs) ≤
      height t.natAbs d.natAbs + spectralConstant + log d.natAbs := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (t : Qbar) (show 0 < 2 by decide)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (d : Qbar) (show 0 < 2 by decide)
  obtain ⟨w, hw⟩ := Shape.hex.exists_root Qbar
  obtain ⟨R, stable, avoid, mem, card⟩ := envelope ht hd (by omega) hr hc w
  have hA : 9 + primeSum (fun _ => 0) ≤ height t.natAbs d.natAbs := by
    rw [HasPrimeSum.zero.eq, add_zero]
    exact le_max_left _ _
  have full : HasPrimeSum (baseGain t.natAbs s.natAbs)
      (primeSum (baseGain t.natAbs s.natAbs)) := ⟨baseGain_finite _ _, rfl⟩
  have corrected := full.sub (HasPrimeSum.factorization d.natAbs)
  have bound := global Shape.hex w R (rowX r) (fun _ => c) q _ _ _ hw stable avoid mem
    (by norm_num [q]) corrected.fin HasPrimeSum.zero.fin
    (infinity hr hc) (finite_places ht hs hd hsub hcop hr hc) hA
  rw [corrected.eq] at bound
  have cpos : 0 < R.card := Finset.card_pos.mpr ⟨_, mem true⟩
  have hcard : (R.card : ℝ) ≤ 4 := by exact_mod_cast card
  have small : log ((Shape.hex.n : ℝ) * R.card / 2) ≤ log 6 := by
    refine log_le_log (by have := Shape.hex.n_pos; positivity) ?_
    simp only [Shape.n, Nat.cast_ofNat]
    linarith only [hcard]
  rw [spectralConstant_eq, ← sub_le_iff_le_add, ← add_assoc]
  exact bound.trans (add_le_add le_rfl (max_le_max le_rfl (add_le_add small le_rfl)))

end
end Hickerson.ShiftPair
