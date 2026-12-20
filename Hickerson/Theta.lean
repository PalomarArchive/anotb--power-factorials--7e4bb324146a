module

public import Hickerson.ThetaBound
public import Hickerson.ThetaBulk
public import Hickerson.ThetaTable

@[expose] public section

namespace Hickerson
open Finset

namespace Theta

/- For m < 65536 we have d ≤ 16. Every extra occurrence is charged at
   most three times, since the relevant primes start at five. -/
theorem reps_small {d : ℕ} (h : d ≤ 16) : reps d ≤ 3 * (514*15) := by
  let u := (range d).filter (fun p => 5 ≤ p ∧ p.Prime)
  have ht : ∑ p ∈ u, wt p ≤ T 15 := by
    apply sum_le_sum_of_subset_of_nonneg
    · exact filter_subset_filter _ (range_mono h)
    · exact fun _ _ _ => Nat.zero_le _
  have hi : reps d ≤ ∑ p ∈ u, 3 * wt p := by
    apply sum_le_sum
    intro p hp
    have hp5 := (mem_filter.mp hp).2.1
    have h3 : (d-1)/p ≤ 3 := Nat.le_of_lt_succ
      ((Nat.div_lt_iff_lt_mul (by omega : 0 < p)).mpr (by omega))
    exact Nat.mul_le_mul_right _ h3
  rw [← mul_sum] at hi
  exact hi.trans (Nat.mul_le_mul_left 3 (ht.trans (T_linear _)))

private def reserve (a : ℕ) : ℕ :=
  (rebates.map (fun t => t.2 * thetaValue (a/t.1))).sum

private theorem saved_eq {a : ℕ} (ha : a < 65536) : saved a = reserve a := by
  unfold saved reserve
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  rw [T_eq_thetaValue _ ((Nat.div_le_self a t.1).trans ha.le)]

private def capacity (a b : ℕ) : ℕ :=
  15*8*1000*256 + 1304*(thetaValue b + 4*514*15) - reserve a

private theorem segment {n d m a b : ℕ} (h : Admissible n d m) (hd : d ≤ 16)
    (ha : 4096 ≤ a) (ham : a ≤ m) (hmb : m ≤ b) (hb : b < 65536) :
    410 * (a*2702) ≤ 3 * capacity a b := by
  have hl := lower_wt (show 2^12 ≤ a from ha)
  have hl' := Nat.mul_le_mul_left a (by omega : 2702 ≤ wt a - 1 - 370)
  have hc := (h a b (by omega) ham hmb).1
  have hc' := cost_upper a b d
  rw [T_eq_thetaValue b hb.le, saved_eq (by omega : a < 65536)] at hc'
  have hr := reps_small hd
  have ht := T_linear (d-1)
  have hs : s d / 2 ≤ 8 := by unfold s; omega
  unfold capacity
  omega

/- Each interval charges the primes up to its right endpoint, grants
   only the savings at its left endpoint, and uses log₂ a ≥ 12. -/
private def cover : ℕ → List ℕ → Bool
  | a, [] => 65536 ≤ a
  | a, b :: rest =>
    (a ≤ b) && (b < 65536) && (3 * capacity a b < 410 * (a*2702)) && cover (b+1) rest

private theorem cover_sound {n d m : ℕ} (h : Admissible n d m) (hd : d ≤ 16)
    (hm : m < 65536) (a : ℕ) (ha : 4096 ≤ a) (ham : a ≤ m)
    (cuts : List ℕ) (hc : cover a cuts = true) : False := by
  induction cuts generalizing a with
  | nil =>
    simp only [cover, decide_eq_true_eq] at hc
    omega
  | cons b rest ih =>
    simp only [cover, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases le_or_gt m b with hb|hb
    · exact (Nat.not_lt_of_ge (segment h hd ha ham hb hc.1.1.2)) hc.1.2
    exact ih (b+1) (by omega) hb hc.2

private def cuts : List ℕ := [
    4218, 4338, 4482, 4642, 4800, 4986, 5178, 5406, 5640, 5856,
    6100, 6336, 6598, 6868, 7158, 7506, 7852, 8232, 8662, 9090,
    9490, 9906, 10336, 10846, 11410, 12036, 12640, 13266, 13920, 14682,
    15426, 16216, 17076, 17980, 19008, 20088, 21210, 22368, 23592, 24906,
    26292, 27790, 29332, 31050, 32838, 34650, 36606, 38712, 40960, 43222,
    45696, 48406, 51282, 54310, 57372, 60622, 64090, 65535]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem certificate : cover 4096 cuts = true := by decide +kernel

theorem below_table {n d m : ℕ} (h : Admissible n d m) (hd : d ≤ 16)
    (hm : m < 65536) : m < 4096 := by
  exact Nat.lt_of_not_ge (fun h' => cover_sound h hd hm 4096 le_rfl h' cuts certificate)

end Theta

/-- An admissible factorial block has second-largest index below 4096. -/
theorem Admissible.cutoff {n d m : ℕ} (h : Admissible n d m) (hd : 2 ≤ d)
    (hm : 128 ≤ m) (hsize : d ≤ m.log2 + 1) : m < 4096 := by
  have hlt := Theta.exclude_large h hd hsize
  have hl : m.log2 < 16 := (Nat.log2_lt (by omega : m ≠ 0)).mpr hlt
  exact Theta.below_table h (by omega) hlt

end Hickerson
