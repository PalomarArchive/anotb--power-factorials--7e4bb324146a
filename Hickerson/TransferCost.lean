module

public import Hickerson.TransferArithmetic
public import Hickerson.ThetaCore

@[expose] public section

/-! Sum the local allowances and use the required factorial a! to collect
all rebates for primes at least the length of the block. -/

namespace Hickerson.Transfer

open Finset

def price (n d b : ℕ) := ∑ p ∈ primes b, charge n d p * wt p

def total (n d b : ℕ) := 15 * (s d / 2) * 1000 * 256 + price n d b

lemma price_add {n d e b : ℕ} (hdn : d + e ≤ n) (hd : 0 < d) :
    price n d b + price (n-d) e b ≤ price n (d+e) b := by
  unfold price
  rw [← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ (charge_add hdn hd (mem_primes.mp hp).2.2)

lemma price_cap {n d b : ℕ} (hd : d ≤ 5) : price n d b ≤ 1304 * T b := by
  unfold price
  change _ ≤ 1304 * ∑ p ∈ primes b, wt p
  rw [Finset.mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [charge, ite_eq_left (hd.trans (mem_primes.mp hp).2.1)]
  exact Nat.mul_le_mul_right _ (le_loss_cap _)

lemma total_add {n d b : ℕ} (hdn : 2+d ≤ n) :
    total n 2 b + total (n-2) d b ≤ total n (2+d) b := by
  have hprice := price_add (b := b) hdn (by decide)
  unfold total s
  omega

lemma sum_difference {u v : ℕ} :
    ∑ p ∈ primes u \ primes v, wt p = T u - T v := by
  rcases le_total v u with hvu | huv
  · have h := sum_sdiff (f := wt) (sub_primes hvu)
    change _ + T v = T u at h
    omega
  · rw [sdiff_eq_empty_iff_subset.mpr (sub_primes huv), sum_empty,
      Nat.sub_eq_zero_of_le (T_mono huv)]

lemma sum_step {a b d : ℕ} (h : a ≤ b) (hd : 0 < d) (t : ℕ × ℕ) (ht : 0 < t.1) :
    (∑ p ∈ primes b, (if d ≤ p ∧ t.1 ≤ a / p then t.2 else 0) * wt p) =
      t.2 * (T (a / t.1) - T (d - 1)) := by
  have hset : (primes b).filter (fun p => d ≤ p ∧ t.1 ≤ a/p) =
      primes (a/t.1) \ primes (d-1) := by
    ext p
    rw [mem_filter, mem_sdiff, mem_primes, mem_primes, mem_primes]
    constructor
    · rintro ⟨⟨_, hp, hp'⟩, hdp, ha⟩
      rw [Nat.le_div_iff_mul_le (by omega : 0 < p), Nat.mul_comm] at ha
      exact ⟨⟨(Nat.le_div_iff_mul_le ht).mpr ha, hp, hp'⟩, fun hv => by
        have := hv.1
        omega⟩
    · rintro ⟨⟨hu, hp, hp'⟩, hv⟩
      have hn : p ≤ b := hu.trans ((Nat.div_le_self _ _).trans h)
      have hdp : d ≤ p := by
        by_contra h'
        exact hv ⟨by omega, hp, hp'⟩
      rw [Nat.le_div_iff_mul_le ht, Nat.mul_comm] at hu
      exact ⟨⟨hn, hp, hp'⟩, hdp, (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr hu⟩
  simp only [ite_mul, zero_mul]
  rw [← sum_filter, hset, ← Finset.mul_sum, sum_difference]

def eligible (a d p : ℕ) (r : List (ℕ × ℕ)) : ℕ :=
  if d ≤ p then discount (a / p) r else 0

lemma sum_eligible {a b d : ℕ} (h : a ≤ b) (hd : 0 < d) (r : List (ℕ × ℕ))
    (hr : ∀ t ∈ r, 0 < t.1) :
    (∑ p ∈ primes b, eligible a d p r * wt p) =
      (r.map (fun t => t.2 * (T (a / t.1) - T (d - 1)))).sum := by
  induction r with
  | nil => simp [eligible, discount]
  | cons t r ih =>
    have aux (p : ℕ) : eligible a d p (t :: r) * wt p =
        (if d ≤ p ∧ t.1 ≤ a / p then t.2 else 0) * wt p + eligible a d p r * wt p := by
      by_cases hdp : d ≤ p <;> simp [hdp, eligible, discount, add_mul]
    simp_rw [aux]
    rw [sum_add_distrib, sum_step h hd t (hr t (by simp)),
      ih (fun u hu => hr _ (List.mem_cons_of_mem _ hu)), List.map_cons, List.sum_cons]

lemma sum_reps {b d : ℕ} (hd : 0 < d) (hdb : d ≤ b) :
    (∑ p ∈ primes b, ((d-1)/p) * wt p) = reps d := by
  have hset : primes (d-1) = (range d).filter (fun p => 5 ≤ p ∧ p.Prime) := by
    rw [primes, Nat.sub_add_cancel hd]
  rw [reps, ← hset]
  symm
  apply sum_subset (sub_primes (by omega))
  intro p hp hdp
  obtain ⟨_, hp', hp''⟩ := mem_primes.mp hp
  have hlt : d-1 < p := lt_of_not_ge (fun h' => hdp (mem_primes.mpr ⟨h', hp', hp''⟩))
  rw [Nat.div_eq_of_lt hlt, zero_mul]

lemma charge_allowance {n d m a p : ℕ} {l : List ℕ}
    (h : Case n d m l) (ha : a ≤ m) (hp : p.Prime) :
    charge n d p + eligible a d p rebates ≤ 1304 * (1 + (d-1)/p) := by
  have hd := h.hd
  have hdn : d ≤ n := (Nat.le_add_left _ _).trans h.hnm
  by_cases hdp : d ≤ p
  · have hval : a / p ≤ padicValNat p (block n d) :=
      (padicValNat_dvd_iff_le_of_ne_one hp.ne_one (block_ne hdn)).mp
        ((pow_div_dvd_factorial a p hp).trans (h.lowDvd ha))
    rw [charge, eligible, ite_eq_left hdp, ite_eq_left hdp, Nat.div_eq_of_lt
      (by omega : d - 1 < p), Nat.add_zero, Nat.mul_one]
    exact loss_add_discount hval
  · rw [eligible, ite_eq_right hdp, add_zero]
    exact (charge_hits hdn hp).trans (Nat.mul_le_mul_left _ (hits_le (by omega) hp.pos))

lemma total_le_cost {n d m a b : ℕ} {l : List ℕ} (h : Case n d m l)
    (ha : a ≤ m) (hb : m ≤ b) (hdb : d ≤ b) :
    total n d b ≤ cost a b d := by
  have hd : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) h.hd
  have hsum :
      (∑ p ∈ primes b, (charge n d p * wt p + eligible a d p rebates * wt p)) ≤
        ∑ p ∈ primes b, 1304 * (wt p + ((d-1)/p) * wt p) := by
    apply sum_le_sum
    intro p hp
    have hmul := Nat.mul_le_mul_right (wt p) (charge_allowance h ha (mem_primes.mp hp).2.2)
    rw [add_mul, mul_assoc 1304, add_mul, one_mul] at hmul
    exact hmul
  have hpos : ∀ t ∈ rebates, 0 < t.1 := by decide
  rw [sum_add_distrib, sum_eligible (ha.trans hb) hd rebates hpos,
      ← Finset.mul_sum, sum_add_distrib, sum_reps hd hdb] at hsum
  change price n d b + _ ≤ 1304 * (T b + reps d) at hsum
  unfold total cost
  omega

end Hickerson.Transfer
