module

public import Separated.Base
public import Power373.Height
public import Power373.Prefix

@[expose] public section

/-! # Two short windows covering the long blocks

For t = ⌊j/2⌋ use the t entries ending at n and the t entries immediately
above n. Every block spanning n of length at least j contains one of these
windows, so one fixed pair of primes suffices for all such blocks.
-/

noncomputable section
open Real Finset Hickerson Power373
namespace Separated

variable {n : ℕ} {H : ℝ}

private theorem subblock {b t k d : ℕ} (hbk : b ≤ k) (hgap : k + t ≤ b + d) :
    block b t ∣ block k d := by
  have hd : d = (k - b) + (t + (d - (k - b) - t)) := by omega
  rw [hd, Hickerson.Transfer.block_add, show k - (k - b) = b by omega,
    Hickerson.Transfer.block_add]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

/-- The central adjacent pair divides every spanning block. -/
theorem common {k d : ℕ} (hs : Span n k d) : block n 2 ∣ block k d :=
  subblock hs.left hs.middle

theorem windows (pair : PairBound) (h : Big n H) : Windows n H := by
  intro j hj hjH
  let t := j / 2
  have ht : 2 ≤ t := by unfold t; omega
  have htj : 2 * t ≤ j := by unfold t; omega
  have hjt : (j : ℝ) ≤ 3 * (t : ℝ) := by
    exact_mod_cast (show j ≤ 3 * t by unfold t; omega)
  have htH : (t : ℝ) ≤ H^4 := (Nat.cast_le.mpr (show t ≤ j by omega)).trans hjH
  have hH : 0 < H := lt_of_lt_of_le (by norm_num) h.high
  have hn := h.hn
  have hmono : H ≤ log ((n + t : ℕ) : ℝ) := by
    rw [h.eq]
    exact Real.log_le_log (Nat.cast_pos.mpr (by omega))
      (Nat.cast_le.mpr (Nat.le_add_right _ _))
  have hshift := big_of_log (show 4 ≤ n + t by omega)
    (h.large.trans (Real.log_le_log hH hmono))
  obtain ⟨r, hr, hdr, hsize⟩ := Power373.«prefix» pair h t ht htH
  obtain ⟨s, hs, hds, hsize'⟩ := Power373.«prefix» pair hshift t ht
    (htH.trans (pow_le_pow_left₀ hH.le hmono 4))
  have hscale := mul_le_mul_of_nonneg_right hjt hH.le
  refine ⟨r, s, hr, hs, ?_, ?_, ?_⟩
  · linarith only [hscale, hsize]
  · have hscale' := mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg t)
    linarith only [hscale, hscale', hsize']
  · intro k d hk hjd
    have hmid := hk.middle
    by_cases hcut : n + t ≤ k
    · exact Or.inr (hds.trans (subblock hcut (by omega)))
    · exact Or.inl (hdr.trans (subblock hk.left (by omega)))


end Separated
