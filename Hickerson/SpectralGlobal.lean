module

public import Hickerson.SpectralPlaces
public import OAI.NumberTheory.Beal.Cyclic.Shape

@[expose] public section

/-! One orientation of the spectral estimate, before summing over T = X and T = 1−X. -/

namespace Hickerson.PairEst

noncomputable section

open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open scoped OAI.NumberTheory.Beal.Cyclic

private theorem envelope {t : ℤ} (ht : t ≠ 0) (ht' : t ≠ 1) {r : Qbar}
    (hr : r ^ 2 = (t : Qbar)) (w : Qbar) :
    ∃ R : Finset Qbar, inverseStable w R ∧
      (∀ z ∈ R, z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1) ∧
      (∀ i, rowX r i / 1 ∈ R) ∧ R.card ≤ 4 := by
  classical
  let S : Finset Qbar := {r, -r}
  have mem (z : Qbar) : z ∈ S ↔ z ^ 2 = (t : Qbar) := by
    rw [← hr, sq_eq_sq_iff_eq_or_eq_neg]
    simp [S]
  have ok (z : Qbar) (hz : z ∈ S) : z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1 := by
    have ht0 : (t : Qbar) ≠ 0 := by exact_mod_cast ht
    have ht1 : (t : Qbar) ≠ 1 := by exact_mod_cast ht'
    have hz' := ((mem z).mp hz).symm
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
    · exact ht0 (by simpa using hz')
    · exact ht1 (by simpa using hz')
    · exact ht1 (by simpa using hz')
  refine ⟨S ∪ S.image Inv.inv, ?_, ?_, ?_, ?_⟩
  · intro z hz σ
    have map (x : Qbar) (hx : x ∈ S) : σ x ∈ S := by
      rw [mem, ← map_pow, (mem x).mp hx, map_intCast]
    simp only [Finset.mem_union, Finset.mem_image] at hz ⊢
    rcases hz with h | ⟨x, hx, rfl⟩
    · exact ⟨fun _ => .inl (map _ h), fun _ => .inr ⟨_, map _ h, rfl⟩⟩
    · rw [map_inv₀, inv_inv]
      exact ⟨fun _ => .inr ⟨_, map _ hx, rfl⟩, fun _ => .inl (map _ hx)⟩
  · intro z hz
    simp only [Finset.mem_union, Finset.mem_image] at hz
    rcases hz with h | ⟨x, hx, rfl⟩
    · exact ok z h
    · simpa [inv_eq_iff_eq_inv] using ok x hx
  · intro i
    rw [div_one]
    exact Finset.mem_union_left _ ((mem _).mpr (row_sq hr i))
  · have hs : S.card ≤ 2 := Finset.card_le_two
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hs (Finset.card_image_le.trans hs))

private theorem infinity {t : ℤ} (ht : t ≠ 0) (hlog : 27 ≤ Real.log t.natAbs)
    {r : Qbar} (hr : r ^ 2 = (t : Qbar)) (i : Bool) (σ : Qbar →+* ℂ) :
    log (‖σ (rowX r i)‖ ^ ((2 : ℝ) / Shape.hex.n) + ‖σ 1‖ ^ ((2 : ℝ) / Shape.hex.n)) ≤
      log t.natAbs / 3 + 1 / 1000 := by
  have hn : ‖σ (rowX r i)‖ ^ 2 = (t.natAbs : ℝ) := by
    rw [← norm_pow, ← map_pow, row_sq hr]
    simp
  have ht0 : 0 < (t.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr ht
  simp only [map_one, norm_one, one_rpow, Shape.n, Nat.cast_ofNat]
  rw [show (2 : ℝ) / 3 = ((2 : ℕ) : ℝ) * (1 / 3) by norm_num,
    rpow_natCast_mul (norm_nonneg _), hn, rpow_def_of_pos ht0, ← div_eq_mul_one_div,
    log_le_iff_le_exp (by positivity), exp_add]
  have big : 1000 ≤ exp (log t.natAbs / 3) :=
    (show 1000 ≤ exp 9 by beal_num).trans (exp_le_exp.mpr (by linarith only [hlog]))
  have eps := mul_le_mul_of_nonneg_left (add_one_le_exp (1 / 1000))
    (exp_pos (log t.natAbs / 3)).le
  linarith only [eps, big]

def expense : ℝ :=
  1 / 1000 + Shape.hex.delta + max 0 (log 6 + Cyclic.budget q)

theorem total_expense : 2 * expense + 4 * log 2 + 3 * log 3 ≤ 10 := by
  simp [expense, Shape.delta, Shape.e, Cyclic.budget, q]
  beal_num

theorem one_orientation (global : Global Shape.Local)
    (t : ℤ) (ht : t ≠ 0) (ht' : t ≠ 1) (hlog : 27 ≤ log t.natAbs) :
    primeSum (gainAt t) ≤ log t.natAbs / 3 + expense := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (t : Qbar) (show 0 < 2 by decide)
  obtain ⟨w, hw⟩ := Shape.hex.exists_root Qbar
  obtain ⟨R, stable, avoid, mem, card⟩ := envelope ht ht' hr w
  have hA : 9 + primeSum (fun _ => 0) ≤ log t.natAbs / 3 + 1 / 1000 := by
    rw [HasPrimeSum.zero.eq]
    linarith only [hlog]
  have bound := global Shape.hex w R (rowX r) (fun _ => 1) q _ _ _ hw stable avoid mem
    (by norm_num [q]) (gain_finite t) HasPrimeSum.zero.fin
    (infinity ht hlog hr) (finite_places ht ht' hr) hA
  have cpos : 0 < R.card := Finset.card_pos.mpr ⟨_, mem true⟩
  have hcard : (R.card : ℝ) ≤ 4 := by exact_mod_cast card
  have small : log ((Shape.hex.n : ℝ) * R.card / 2) ≤ log 6 := by
    refine log_le_log (by have := Shape.hex.n_pos; positivity) ?_
    simp only [Shape.n, Nat.cast_ofNat]
    linarith only [hcard]
  unfold expense
  refine bound.trans ?_
  rw [← add_assoc, ← add_assoc]
  exact add_le_add le_rfl (max_le_max le_rfl (add_le_add small le_rfl))

end

end Hickerson.PairEst
