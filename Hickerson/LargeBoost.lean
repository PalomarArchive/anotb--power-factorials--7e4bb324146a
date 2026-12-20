module

public import Hickerson.Residues

@[expose] public section

namespace Hickerson

def floorsAux (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j+1, a => a / p + floorsAux p j (a / p)

/-- First twelve summands in Legendre's formula. -/
def floors (a p : ℕ) : ℕ := floorsAux p 12 a

theorem floors_dvd (a p : ℕ) (hp : p.Prime) : p^(floors a p) ∣ a.factorial := by
  suffices ∀ j a : ℕ, p ^ floorsAux p j a ∣ a.factorial from this 12 a
  intro j
  induction j with
  | zero => simp [floorsAux]
  | succ j ih =>
    intro a
    refine dvd_trans ?_ (Nat.factorial_dvd_factorial (Nat.mul_div_le a p))
    rw [hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _),
      Nat.factorization_factorial_mul hp, floorsAux, Nat.add_comm]
    exact Nat.add_le_add_right ((hp.pow_dvd_iff_le_factorization
      (Nat.factorial_ne_zero _)).mp (ih (a/p))) _

def Boost (n d a x z : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime →
    p^(floors a p + (if p = 2 then x else if p = 3 then z else 0)) ∣ block n d

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem small_facts : ∀ a : Fin 301,
    a.val.factorial ≤ 2^(7 * floors a.val 2) ∧
    a.val.factorial ≤ 2^(floors a.val 2 + 12 * floors a.val 3) := by
  decide +kernel

private def orders (l : List ℕ) (p : ℕ) : ℕ := (l.map (fun a => floors a p)).sum

private theorem orders_dvd (l : List ℕ) (p : ℕ) (hp : p.Prime) :
    p ^ orders l p ∣ (l.map Nat.factorial).prod := by
  induction l with
  | nil => simp [orders]
  | cons a l ih =>
    rw [show orders (a :: l) p = floors a p + orders l p from rfl, pow_add,
      List.map_cons, List.prod_cons]
    exact mul_dvd_mul (floors_dvd _ _ hp) ih

private theorem prod_bounds (l : List ℕ) (hl : ∀ a ∈ l, a ≤ 300) :
    (l.map Nat.factorial).prod ≤ 2^(7 * orders l 2) ∧
    (l.map Nat.factorial).prod ≤ 2^(orders l 2 + 12 * orders l 3) := by
  induction l with
  | nil => simp [orders]
  | cons a l ih =>
    have h := small_facts ⟨a, Nat.lt_succ_of_le (hl a (by simp))⟩
    have hh := ih fun b hb => hl b (List.mem_cons_of_mem a hb)
    have he (p : ℕ) : orders (a :: l) p = floors a p + orders l p := rfl
    rw [List.map_cons, List.prod_cons, he, he, Nat.mul_add, Nat.mul_add,
      add_add_add_comm (floors a 2), pow_add, pow_add]
    exact ⟨Nat.mul_le_mul h.1 hh.1, Nat.mul_le_mul h.2 hh.2⟩

/-- A lower bound on the size of the product after removing m! forces
extra powers of 2 or a combination of powers of 2 and 3. -/
theorem Case.boost {n m a b h x y z : ℕ} {l : List ℕ} (hc : Case n 2 m l)
    (ha : a ≤ m) (hb : m ≤ b) (hB : b ≤ 300) (hn : 2^h ≤ n)
    (h2 : b.factorial * 2^(7*x) < 2^(2*h+6))
    (h3 : b.factorial * 2^(y+12*z) < 2^(2*h+11)) :
    Boost n 2 a y 0 ∨ Boost n 2 a x z := by
  let r := l.erase m
  let Z := (r.map Nat.factorial).prod
  have hprod : block n 2 = m.factorial * Z := by
    rw [← hc.prod]
    exact ((List.perm_cons_erase hc.mem).map Nat.factorial).prod_eq
  have getBoost (u v : ℕ) (hu : u ≤ orders r 2) (hv : v ≤ orders r 3) :
      Boost n 2 a u v := by
    intro p hp
    have hle : (if p = 2 then u else if p = 3 then v else 0) ≤ orders r p := by
      split_ifs with hp2 hp3
      · exact hp2.symm ▸ hu
      · exact hp3.symm ▸ hv
      · exact Nat.zero_le _
    rw [hprod, pow_add]
    exact mul_dvd_mul ((floors_dvd _ _ hp).trans (Nat.factorial_dvd_factorial ha))
      ((pow_dvd_pow p hle).trans (orders_dvd r p hp))
  by_cases hy : y ≤ orders r 2
  · exact Or.inl (getBoost y 0 hy (Nat.zero_le _))
  have hz := prod_bounds r fun c hcr =>
    ((hc.bounds c (List.mem_of_mem_erase hcr)).2.trans hb).trans hB
  have hnm := hc.hnm
  have hsize : 2^(2*h) ≤ 2 * (b.factorial * Z) := calc
    _ = 2^h * 2^h := by rw [show 2*h = h+h by omega, pow_add]
    _ ≤ n * (2 * (n-1)) := Nat.mul_le_mul hn (hn.trans (by omega))
    _ = 2 * block n 2 := by simp [block, Finset.prod_range_succ, Nat.mul_left_comm]
    _ ≤ _ := by rw [hprod]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.factorial_le hb))
  have bound (k t : ℕ) (ht : Z ≤ 2^t) :
      2^(2*h+k) ≤ b.factorial * 2^(t+(k+1)) := by
    rw [pow_add, pow_add 2 t, pow_succ]
    calc
      _ ≤ 2 * (b.factorial * 2^t) * 2^k :=
        Nat.mul_le_mul_right _ (hsize.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht)))
      _ = _ := by ac_rfl
  right
  apply getBoost
  · by_contra! hx
    exact (not_le.mpr h2) ((bound 6 _ hz.1).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))))
  · by_contra! hv
    exact (not_le.mpr h3) ((bound 11 _ hz.2).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))))

end Hickerson
