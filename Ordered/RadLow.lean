module

public import Ordered.Base

@[expose] public section

/-! # A lower estimate for the sum of logarithmic radicals

The pair input applies to both x, x+1 and x(x+2), (x+1)^2.
The second pair controls three consecutive entries with an extra
contribution of one sixth of their total logarithm. -/

noncomputable section
open Real Finset Power373 Power373.TailLog
namespace Ordered

private lemma primeLog_mul_le (x y : ℕ) :
    primeLog (x*y) ≤ primeLog x + primeLog y := by
  unfold primeLog
  rw [← Nat.sum_primeFactors_gcd_add_sum_primeFactors_mul x y (fun p => log p)]
  exact le_add_of_nonneg_left (sum_nonneg fun p _ => Real.log_natCast_nonneg p)

private lemma primeLog_sq (x : ℕ) : primeLog (x^2) = primeLog x := by
  unfold primeLog
  rw [Nat.primeFactors_pow x (by decide : (2 : ℕ) ≠ 0)]

private lemma log_nat_mono {x y : ℕ} (hx : 1 ≤ x) (h : x ≤ y) : log x ≤ log y := by
  exact Real.log_le_log (by exact_mod_cast (show 0 < x by omega)) (by exact_mod_cast h)

private def gain (b K : ℝ) (x : ℕ) : ℝ :=
  6*b*primeLog x - 3*log x + 3*K

private lemma pair_gain {b K : ℝ} (hb : 1 ≤ b) (inp : PairInput b K)
    {x : ℕ} (hx : 1 ≤ x) : 0 ≤ gain b K x + gain b K (x+1) := by
  have h := inp x hx
  have hm := log_nat_mono hx (Nat.le_succ x)
  have hr := mul_le_mul_of_nonneg_left (primeLog_mul_le x (x+1))
    (show 0 ≤ b by linarith only [hb])
  unfold gain
  linarith only [h, hm, hr]

private lemma triple_gain {b K : ℝ} (hb : 1 ≤ b) (hK : 0 ≤ K) (inp : PairInput b K)
    {a x : ℕ} (ha : 1 ≤ a) (hax : a ≤ x) :
    3*log a ≤ gain b K x + gain b K (x+1) + gain b K (x+2) := by
  have hx : 1 ≤ x := ha.trans hax
  have hv : 1 ≤ x*(x+2) := Nat.mul_pos hx (by omega)
  have he : x*(x+2)+1 = (x+1)^2 := by ring
  have h := inp _ hv
  have hm := log_nat_mono hv (show x*(x+2) ≤ x*(x+2)+1 from Nat.le_succ _)
  rw [he, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h hm
  have hx' : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  rw [Nat.cast_mul, Real.log_mul hx'.ne' (by positivity)] at hm
  have hr : primeLog (x*(x+2)*(x+1)^2) ≤ primeLog x + primeLog (x+1) + primeLog (x+2) := by
    have hs := primeLog_mul_le (x*(x+2)) ((x+1)^2)
    rw [primeLog_sq] at hs
    linarith only [hs, primeLog_mul_le x (x+2)]
  have hbr := mul_le_mul_of_nonneg_left hr (show 0 ≤ b by linarith only [hb])
  have h₁ := log_nat_mono ha hax
  have h₂ := log_nat_mono ha (show a ≤ x+1 by omega)
  have h₃ := log_nat_mono ha (show a ≤ x+2 by omega)
  unfold gain
  linarith only [h, hm, hbr, h₁, h₂, h₃, hK]

private def surplus (b K : ℝ) (a k : ℕ) : ℝ :=
  6*b*radMass a k - 3*log (block a k) + 3*(k:ℝ)*K

private lemma surplus_step (b K : ℝ) (a k : ℕ) :
    surplus b K a (k+1) = surplus b K a k + gain b K (a+k+1) := by
  have hprod : block a (k+1) = (a+k+1)*block a k := by
    unfold block
    rw [show a+(k+1) = a+k+1 by omega,
      ← insert_Ioc_right_eq_Ioc_add_one (Nat.le_add_right a k)]
    simp
  have hsum : radMass a (k+1) = primeLog (a+k+1) + radMass a k := by
    unfold radMass
    rw [show a+(k+1) = a+k+1 by omega,
      ← insert_Ioc_right_eq_Ioc_add_one (Nat.le_add_right a k)]
    simp
  have hpos : 0 < (block a k : ℝ) := by exact_mod_cast block_pos a k
  unfold surplus gain
  rw [hsum, hprod, Nat.cast_mul, Real.log_mul (by positivity) hpos.ne',
    Nat.cast_add k 1, Nat.cast_one]
  ring

private lemma surplus_pair {b K : ℝ} (hb : 1 ≤ b) (inp : PairInput b K) (a k : ℕ) :
    surplus b K a k ≤ surplus b K a (k+2) := by
  change _ ≤ surplus b K a (k+1+1)
  rw [surplus_step, surplus_step, add_assoc]
  exact le_add_of_nonneg_right (pair_gain hb inp (x := a+k+1) (by omega))

private lemma surplus_triple {b K : ℝ} (hb : 1 ≤ b) (hK : 0 ≤ K) (inp : PairInput b K)
    {a : ℕ} (ha : 1 ≤ a) (k : ℕ) :
    surplus b K a k + 3*log a ≤ surplus b K a (k+3) := by
  change _ ≤ surplus b K a (k+1+1+1)
  rw [surplus_step, surplus_step, surplus_step,
    add_assoc (surplus b K a k), add_assoc (surplus b K a k)]
  exact add_le_add le_rfl (triple_gain hb hK inp ha (x := a+k+1) (by omega))

private lemma surplus_lower {b K : ℝ} (hb : 1 ≤ b) (hK : 0 ≤ K) (inp : PairInput b K)
    {a k : ℕ} (ha : 1 ≤ a) (hk : 2 ≤ k) :
    max ((k:ℝ)-4) 0 * log a ≤ surplus b K a k := by
  have hlog := Real.log_natCast_nonneg a
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hs : k ≤ 4
    · have hz : surplus b K a 0 = 0 := by simp [surplus, radMass, block]
      have htwo := surplus_pair hb inp a 0
      rw [hz] at htwo
      rw [max_eq_right (sub_nonpos.mpr (by exact_mod_cast hs : (k:ℝ) ≤ 4)), zero_mul]
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl
      · exact htwo
      · have hthree := surplus_triple hb hK inp ha 0
        rw [hz, zero_add] at hthree
        exact (mul_nonneg (by norm_num) hlog).trans hthree
      · exact htwo.trans (surplus_pair hb inp a 2)
    obtain ⟨j, rfl⟩ : ∃ j, k = j+3 := ⟨k-3, by omega⟩
    have hj := ih j (by omega) (by omega)
    have hmax : max (((j+3 : ℕ):ℝ)-4) 0 ≤ max ((j:ℝ)-4) 0 + 3 := by
      refine max_le ?_ ?_
      · rw [Nat.cast_add, Nat.cast_ofNat]
        linarith only [le_max_left ((j:ℝ)-4) 0]
      · linarith only [le_max_right ((j:ℝ)-4) 0]
    refine (mul_le_mul_of_nonneg_right hmax hlog).trans ?_
    rw [add_mul]
    exact (add_le_add hj le_rfl).trans (surplus_triple hb hK inp ha j)

/-- The logarithmic radical mass of an interval, including the gain from
consecutive triples on all but at most four entries. -/
theorem rad_lower {b K : ℝ} (hb : 1 ≤ b) (hK : 0 ≤ K) (inp : PairInput b K)
    {a k : ℕ} (ha : 1 ≤ a) (hk : 2 ≤ k) :
    (1/(2*b)) * log (block a k) + max ((k:ℝ)-4) 0 / (6*b) * log a -
      (k:ℝ)*K/(2*b) ≤ radMass a k := by
  have h := surplus_lower hb hK inp ha hk
  unfold surplus at h
  have hb' : 0 < b := by linarith only [hb]
  field_simp
  linarith only [h]

end Ordered
