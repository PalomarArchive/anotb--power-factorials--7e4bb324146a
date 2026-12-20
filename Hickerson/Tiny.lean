module

public import Hickerson.Size
public import Hickerson.Endgame

@[expose] public section

/-!
Finite calculation below 2^20. A prime gap check suffices to bound the
block length up to 4095. Above 4095 we only inspect the residue classes
forced by the valuation estimate in Size.lean.
-/

namespace Hickerson
namespace TinyBounds

open Finset

variable {n d m : ℕ} {l : List ℕ}

private lemma short_block (h : Case n d m l) (lo : 17 ≤ n) (hi : n < 2^12) :
    d ≤ 48 ∧ m ≤ 63 := by
  have hnm := h.hnm
  have hd : d ≤ 48 := by
    by_contra! hd
    have ex : ∃ p ≤ n, n - p < d ∧ p.Prime := by
      by_cases h80 : n < 80
      · exact ⟨31, by omega, by omega, by decide⟩
      have primes : ∀ i : Fin 256, 5 ≤ i.val → ∃ j : Fin 34,
          Nat.gcd (16*i.val-j.val) (Nat.factorial 63) = 1 := by decide +kernel
      obtain ⟨j,hp⟩ := primes ⟨n/16, by omega⟩ (by dsimp; omega)
      refine ⟨16*(n/16)-j.val, by omega, by omega, Nat.prime_def_le_sqrt.mpr
        ⟨by omega, ?_⟩⟩
      intro a ha hb hdiv
      have hu : Nat.sqrt (16*(n/16)-j.val) < 64 := Nat.sqrt_lt.mpr (by omega)
      have hva := Nat.dvd_gcd hdiv (Nat.dvd_factorial (by omega) (by omega : a ≤ 63))
      change Nat.gcd (16*(n/16)-j.val) (Nat.factorial 63) = 1 at hp
      rw [hp, Nat.dvd_one] at hva
      omega
    obtain ⟨p,hpn,hr,hp⟩ := ex
    have hv := dvd_prod_of_mem (fun i => n-i) (mem_range.mpr hr)
    rw [Nat.sub_sub_self hpn] at hv
    have := h.le_of_prime_dvd hp hv
    omega
  refine ⟨hd, ?_⟩
  by_contra! hm
  obtain ⟨r, -, hr, hdiv⟩ := h.residue_le hm hd 2 12 50 Nat.prime_two
    (by decide +kernel) (by decide +kernel)
  have := Nat.le_of_dvd (by omega : 0 < n - r) hdiv
  omega

private lemma smooth (h : Case n d m l) (hn : n < 2^20)
    {r b : ℕ} (hr : r < d) (hb : m ≤ b) : (n-r) ∣ b.factorial^20 := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr ?_
  intro p k hp hpk
  rcases k with _ | k
  · simp
  have hdiv : n-r ∣ block n d := dvd_prod_of_mem (fun i => n-i) (mem_range.mpr hr)
  have hpm := h.le_of_prime_dvd hp ((dvd_pow_self p (Nat.succ_ne_zero k)).trans
    (hpk.trans hdiv))
  have hnm := h.hnm
  have hkb : 2^(k+1) < 2^20 := lt_of_le_of_lt
      ((Nat.pow_le_pow_left hp.two_le _).trans (Nat.le_of_dvd (by omega) hpk))
      ((Nat.sub_le n r).trans_lt hn)
  have hle : k+1 ≤ 20 := ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hkb).le
  exact (pow_dvd_pow p hle).trans (pow_dvd_pow_of_dvd (hp.dvd_factorial.mpr (hpm.trans hb)) _)

/-- A product of factorials above 1 with at most one factor of 2 can
only be the empty product, 2!, or 3!. -/
private lemma leftovers (l : List ℕ) (hl : ∀ i ∈ l, 2 ≤ i) :
    let q := (l.map Nat.factorial).prod
    q = 1 ∨ q = 2 ∨ q = 6 ∨ 4 ∣ q := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hl a (by simp)
    have hx := ih (fun i hi => hl i (List.mem_cons_of_mem _ hi))
    simp only [List.map_cons, List.prod_cons]
    rcases show a = 2 ∨ a = 3 ∨ 4 ≤ a by omega with rfl | rfl | h4
    · rw [show Nat.factorial 2 = 2 by decide]
      dsimp at hx
      omega
    · rw [show Nat.factorial 3 = 6 by decide]
      dsimp at hx
      omega
    · right; right; right
      exact dvd_mul_of_dvd_left
        ((by decide : 4 ∣ Nat.factorial 4).trans (Nat.factorial_dvd_factorial h4)) _

private def trial (n d m : ℕ) : Bool :=
  let q := n.descFactorial d / m.factorial
  (q == 1 || q == 2 || q == 6 || q % 4 == 0) &&
    (List.range d).all (fun r => m.factorial^20 % (n-r) == 0)

private theorem trial_true (h : Case n d m l) (hn : n < 2^20) : trial n d m := by
  have hp := ((List.perm_cons_erase h.mem).map Nat.factorial).prod_eq
  rw [h.prod, List.map_cons, List.prod_cons, block, ← Nat.descFactorial_eq_prod_range] at hp
  simp only [trial, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range, ← Nat.dvd_iff_mod_eq_zero]
  refine ⟨?_, fun i hi => smooth h hn hi le_rfl⟩
  rw [hp, Nat.mul_div_cancel_left _ m.factorial_pos]
  have hl := leftovers (l.erase m) (fun i hi => (h.bounds i (List.mem_of_mem_erase hi)).1)
  simpa only [or_assoc] using hl

/-- Scan candidate values of the largest factorial argument. Stop as soon
as the factorial fails to divide the block. -/
private def probeM (n d i : ℕ) : ℕ → Bool
  | 0 => false
  | k+1 => if n.descFactorial d % i.factorial == 0 then
      trial n d i || probeM n d (i+1) k else false

private theorem probeM_true (h : Case n d m l) (hn : n < 2^20) {i k : ℕ}
    (hi : i ≤ m) (hk : m < i+k) : probeM n d i k := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    have hv := h.lowDvd hi
    rw [block, ← Nat.descFactorial_eq_prod_range] at hv
    rw [probeM, ite_eq_left (beq_iff_eq.mpr (Nat.dvd_iff_mod_eq_zero.mp hv)), Bool.or_eq_true]
    rcases hi.eq_or_lt with rfl | ht
    · exact .inl (trial_true h hn)
    · exact .inr (ih (by omega) (by omega))

/-- As the block extends, the upper bound on m decreases. Once a new term
cannot be smooth, longer blocks are impossible as well. -/
private def probeD (n i : ℕ) : ℕ → Bool
  | 0 => false
  | k+1 =>
    let b := min 63 (n-i)
    if b.factorial^20 % (n-(i-1)) == 0 then
      probeM n i 2 (b-1) || probeD n (i+1) k else false

private theorem probeD_true (h : Case n d m l) (hn : n < 2^20) (hm : m ≤ 63)
    {i k : ℕ} (hi : 2 ≤ i) (hid : i ≤ d) (hk : d < i+k) : probeD n i k := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    have hnm := h.hnm
    have hb : m ≤ min 63 (n-i) := by omega
    have hv := smooth h hn (show i-1 < d by omega) hb
    simp only [probeD, beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero, hv, ↓reduceIte, Bool.or_eq_true]
    rcases hid.eq_or_lt with rfl | ht
    · exact .inl (probeM_true h hn h.hm (by omega))
    · exact .inr (ih (by omega) (by omega) (by omega))

private def seed (n : ℕ) : Bool :=
  (17 ≤ n) && ((Nat.factorial 63)^20 % n == 0) && probeD n 2 47

private theorem seed_true (h : Case n d m l) (lo : 17 ≤ n) (hi : n < 2^12) :
    seed n := by
  have hn : n < 2^20 := by omega
  obtain ⟨hd,hm⟩ := short_block h lo hi
  have hv := smooth h hn (show 0 < d from lt_of_lt_of_le (by decide) h.hd) hm
  simp only [Nat.sub_zero] at hv
  simp only [seed, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero]
  exact ⟨⟨lo,hv⟩, probeD_true h hn hm le_rfl h.hd (by omega)⟩

private def shell (j d : ℕ) : Bool :=
  let q := 2 ^ tinyPower d j
  (List.range (2^(j+1) / q + 1)).all fun z =>
    (List.range d).all fun r =>
      let n := z*q+r
      n < 2^j || !((Nat.factorial 31)^20 % n == 0 &&
        (Nat.factorial 31)^20 % (n-1) == 0 && probeM n d 2 30)

private theorem shell_false (h : Case n d m l) (hn : n < 2^20) (hd : d ≤ 14)
    (hm : m < 32) {j : ℕ} (hj : 1 ≤ j) (lo : 2^j ≤ n) (hi : n < 2^(j+1)) :
    ¬ shell j d := by
  obtain ⟨r, hr, z, hz⟩ := h.tiny_residue hd hm hj lo
  have hnm := h.hnm
  have h0 := h.hd
  have hz' : z * 2 ^ tinyPower d j + r = n := by rw [mul_comm]; omega
  have hz'' : z ≤ 2^(j+1) / 2 ^ tinyPower d j :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
  have h1 : m ≤ 31 := by omega
  have h2 := smooth h hn (show 0 < d by omega) h1
  rw [Nat.sub_zero] at h2
  have h3 := smooth h hn (show 1 < d by omega) h1
  intro H
  simp only [shell, List.all_eq_true, List.mem_range] at H
  have hs := H z (by omega) r hr
  rw [hz'] at hs
  have h4 : probeM n d 2 30 := probeM_true h hn h.hm (by omega)
  simp [Nat.dvd_iff_mod_eq_zero.mp h2, Nat.dvd_iff_mod_eq_zero.mp h3, h4, not_lt.mpr lo] at hs

set_option maxHeartbeats 1000000 in
private theorem all_seeds : ∀ u v : Fin 64, ¬ seed (u.val*64 + v.val) := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem all_shells : ∀ j : Fin 8, ∀ d : Fin 13, shell (j.val+12) (d.val+2) := by
  decide +kernel

end TinyBounds

open TinyBounds

theorem Case.tiny {n d m : ℕ} {l : List ℕ} (h : Case n d m l) (hn : n < 2^20) :
    Listed n d l := by
  by_cases h16 : n ≤ 16
  · exact h.endgame h16
  by_cases h12 : n < 2^12
  · have t := all_seeds ⟨n/64,by omega⟩ ⟨n%64,by omega⟩
    dsimp at t
    rw [show n / 64 * 64 + n % 64 = n by omega] at t
    exact (t (seed_true h (by omega) h12)).elim
  obtain ⟨hd, hm⟩ := h.tiny_size (by omega) hn
  have h2 := h.hd
  let j := Nat.log 2 n
  have hj : 12 ≤ j := Nat.le_log_of_pow_le (by decide) (by omega)
  have hlo : 2^j ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hhi : n < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) n
  have hj' : j < 20 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hlo.trans_lt hn)
  have t := all_shells ⟨j-12, by omega⟩ ⟨d-2, by omega⟩
  dsimp at t
  rw [Nat.sub_add_cancel hj, Nat.sub_add_cancel h2] at t
  exact (shell_false h hn hd hm (by omega : 1 ≤ j) hlo hhi t).elim


end Hickerson
