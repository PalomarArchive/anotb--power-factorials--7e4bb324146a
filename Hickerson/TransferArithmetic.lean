module

public import Mathlib.Algebra.BigOperators.Associated
public import Hickerson.Residues
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Arithmetic of the charge assigned to a block of consecutive integers.
A prime at least the block length occurs in at most one position. For a
smaller prime we pay the full charge separately at each occurrence. -/

namespace Hickerson.Transfer

open Finset

def primes (b : ℕ) := (range (b+1)).filter (fun p => 5 ≤ p ∧ p.Prime)

lemma mem_primes {p b : ℕ} : p ∈ primes b ↔ p ≤ b ∧ 5 ≤ p ∧ p.Prime := by
  simp [primes]

lemma sub_primes {a b : ℕ} (hab : a ≤ b) : primes a ⊆ primes b := by
  intro i hi
  obtain ⟨h, hi'⟩ := mem_primes.mp hi
  exact mem_primes.mpr ⟨h.trans hab, hi'⟩

def discount (k : ℕ) (r : List (ℕ × ℕ)) : ℕ :=
  (r.map (fun t => if t.1 ≤ k then t.2 else 0)).sum

lemma discount_bound (k : ℕ) (r : List (ℕ × ℕ)) :
    discount k r ≤ (r.map Prod.snd).sum := by
  induction r with
  | nil => simp [discount]
  | cons t r ih =>
    simp only [discount, List.map_cons, List.sum_cons] at ih ⊢
    exact Nat.add_le_add (by split <;> omega) ih

lemma discount_mono {u v : ℕ} (huv : u ≤ v) (r : List (ℕ × ℕ)) :
    discount u r ≤ discount v r := by
  induction r with
  | nil => simp [discount]
  | cons t r ih =>
    simp only [discount, List.map_cons, List.sum_cons] at ih ⊢
    exact Nat.add_le_add (by split_ifs <;> omega) ih

lemma loss_zero : loss 0 = 0 := by rfl

lemma le_loss_cap (k : ℕ) : loss k ≤ 1304 := by
  unfold loss
  split <;> omega

lemma loss_antitone {u v : ℕ} (hu : u ≠ 0) (huv : u ≤ v) : loss v ≤ loss u := by
  have hv : v ≠ 0 := by omega
  simp only [loss, ite_eq_right hu, ite_eq_right hv]
  exact Nat.sub_le_sub_left (discount_mono huv rebates) _

lemma loss_add_discount {u v : ℕ} (huv : u ≤ v) :
    loss v + discount u rebates ≤ 1304 := by
  have h₁ := discount_mono huv rebates
  have h₂ := discount_bound v rebates
  rw [show (rebates.map Prod.snd).sum = 1304 by decide] at h₂
  change (if v = 0 then 0 else 1304 - discount v rebates) + _ ≤ _
  split <;> omega

def hits (n d p : ℕ) : ℕ := n / p - (n-d) / p

lemma hits_le {n d p : ℕ} (hd : 0 < d) (hp : 0 < p) :
    hits n d p ≤ 1 + (d-1)/p := by
  have h₁ := Nat.lt_mul_div_succ (n-d) hp
  have h₂ := Nat.lt_mul_div_succ (d-1) hp
  rw [mul_add, mul_one] at h₁ h₂
  have hj : n / p < (n-d) / p + (d-1)/p + 2 := by
    apply Nat.div_lt_of_lt_mul
    rw [mul_add, mul_add]
    omega
  unfold hits
  apply Nat.sub_le_of_le_add
  rw [show 1 + (d - 1) / p + (n - d) / p = (n-d)/p + (d-1)/p + 1 by ac_rfl]
  exact Nat.le_of_lt_succ hj

lemma hits_add (n d e p : ℕ) :
    hits n (d+e) p = hits n d p + hits (n-d) e p := by
  unfold hits
  rw [← Nat.sub_sub]
  have h₁ := Nat.div_le_div_right (Nat.sub_le n d) (c := p)
  have h₂ := Nat.div_le_div_right (Nat.sub_le (n-d) e) (c := p)
  omega

lemma hits_pos {n d p : ℕ} (hdn : d ≤ n) (hp : p.Prime) (hdvd : p ∣ block n d) :
    0 < hits n d p := by
  rw [block, hp.prime.dvd_finsetProd_iff] at hdvd
  obtain ⟨i, hi, hpi⟩ := hdvd
  have hi' := mem_range.mp hi
  have h₁ := Nat.div_le_div_right (Nat.sub_le n i) (c := p)
  have h₂ : (n-d)/p < (n-i)/p := by
    rw [Nat.lt_div_iff_mul_lt_of_dvd hp.ne_zero hpi, mul_comm]
    exact (Nat.mul_div_le (n-d) p).trans_lt (by omega)
  unfold hits
  omega

lemma block_add (n d e : ℕ) :
    block n (d + e) = block n d * block (n-d) e := by
  simp only [block, prod_range_add, Nat.sub_sub]

lemma block_two (n : ℕ) : block n 2 = n * (n-1) := by
  simp [block, prod_range_succ]

lemma block_three (n : ℕ) : block n 3 = n * (n-1) * (n-2) := by
  simp [block, prod_range_succ]

lemma block_ne {n d : ℕ} (hdn : d ≤ n) : block n d ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ hi =>
    Nat.sub_ne_zero_of_lt ((mem_range.mp hi).trans_le hdn)

def charge (n d p : ℕ) : ℕ :=
  if d ≤ p then loss (padicValNat p (block n d))
  else 1304 * hits n d p

lemma charge_hits {n d p : ℕ} (hdn : d ≤ n) (hp : p.Prime) :
    charge n d p ≤ 1304 * hits n d p := by
  unfold charge
  split
  · by_cases h : p ∣ block n d
    · have ht := hits_pos hdn hp h
      have hb := le_loss_cap (padicValNat p (block n d))
      omega
    · rw [padicValNat.eq_zero_of_not_dvd h, loss_zero]
      exact Nat.zero_le _
  · exact le_rfl

lemma charge_add {n d e p : ℕ} (hdn : d + e ≤ n)
    (hd : 0 < d) (hp : p.Prime) :
    charge n d p + charge (n-d) e p ≤ charge n (d+e) p := by
  by_cases h : d+e ≤ p
  · let _ : Fact p.Prime := ⟨hp⟩
    have ht := hits_le (n := n) (d := d+e) (by omega) hp.pos
    rw [Nat.div_eq_of_lt (by omega : d + e - 1 < p), hits_add] at ht
    have hu : d ≤ n := by omega
    have hv : e ≤ n-d := by omega
    rw [charge, charge, charge, ite_eq_left (by omega : d ≤ p), ite_eq_left (by omega : e ≤ p),
      ite_eq_left h, block_add, padicValNat.mul (block_ne hu) (block_ne hv)]
    by_cases h₁ : p ∣ block n d
    · have ht' := hits_pos hu hp h₁
      have h₂ : ¬ p ∣ block (n-d) e := fun h₂ => by
        have := hits_pos hv hp h₂
        omega
      rw [padicValNat.eq_zero_of_not_dvd h₂, loss_zero, add_zero, add_zero]
    · rw [padicValNat.eq_zero_of_not_dvd h₁, loss_zero, zero_add, zero_add]
  · rw [show charge n (d+e) p = 1304 * hits n (d+e) p by unfold charge; rw [ite_eq_right h],
      hits_add, mul_add]
    exact Nat.add_le_add (charge_hits (by omega) hp) (charge_hits (by omega) hp)

end Hickerson.Transfer
