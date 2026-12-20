module

public import Hickerson.LargeCertificate
public import Hickerson.LargeBoost
public import Hickerson.LargeBudget

@[expose] public section

/-!
Each prime p in a certificate supplies a prime power dividing n-r for
some r in [0,d). The coefficient is stored as a small multiple of the
quotient D divided by that prime power. The verifier checks the resulting
divisibility directly and makes no assumption about the certificate source.
-/

namespace Hickerson.Large

abbrev Atom := ℕ × ℕ

def primeOK (p : ℕ) : Bool :=
  p == 2 || p == 3 || ((p ≤ 65536) && Theta.testPrime p)

private theorem primeOK_sound {p : ℕ} (h : primeOK p = true) : p.Prime := by
  simp only [primeOK, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with (rfl | rfl) | ⟨hb, hx⟩
  · exact Nat.prime_two
  · exact Nat.prime_three
  · exact ((Theta.testPrime_iff hb).mp hx).2

def totalExp (a x z p : ℕ) :=
  floors a p + (if p = 2 then x else if p = 3 then z else 0)

def primePower (a hi x z p : ℕ) :=
  p ^ (totalExp a x z p - floors (hi - 1) p)

def coeff (D a hi x z : ℕ) (w : Atom) :=
  w.2 * (D / primePower a hi x z w.1)

def checkAtom (D a hi x z : ℕ) (w : Atom) : Bool :=
  let p := w.1
  let t := floors (hi - 1) p
  primeOK p && decide (t ≤ totalExp a x z p) &&
    decide (¬ p ^ (t+1) ∣ (hi-1).factorial) &&
    decide (D ∣ coeff D a hi x z w * primePower a hi x z p)

private theorem checkAtom_sound {n d m a hi x z D : ℕ} {l : List ℕ} {w : Atom}
    (h : Case n d m l) (hd : d ≤ hi) (hb : Boost n d a x z)
    (hc : checkAtom D a hi x z w = true) :
    ∃ r, r < hi ∧ r < n ∧
      coeff D a hi x z w * n ≡ coeff D a hi x z w * r [MOD D] := by
  simp only [checkAtom, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hp, hle⟩, ht⟩, hD⟩ := hc
  have hprime := primeOK_sound hp
  let p := w.1
  let t := floors (hi-1) p
  have ht' : ¬p^(t+1) ∣ (d-1).factorial :=
    fun hh => ht (hh.trans (Nat.factorial_dvd_factorial (Nat.sub_le_sub_right hd 1)))
  have hv : p ^ (totalExp a x z p - t + t) ∣ block n d := by
    rw [Nat.sub_add_cancel hle]
    exact hb p hprime
  obtain ⟨r, hr, hdvd⟩ := h.residue p (totalExp a x z p - t) t hprime hv ht'
  have hrn := hr.trans_le ((Nat.le_add_left _ _).trans h.hnm)
  refine ⟨r, hr.trans_le hd, hrn, ?_⟩
  have hdiv : D ∣ coeff D a hi x z w * (n-r) :=
    hD.trans (Nat.mul_dvd_mul_left _ hdvd)
  rw [Nat.mul_sub] at hdiv
  exact ((Nat.modEq_iff_dvd' (Nat.mul_le_mul_left _ hrn.le)).mpr hdiv).symm

structure Cert where
  D : ℕ
  reference : ℕ
  atoms : List Atom

def Cert.check (c : Cert) (a hi B x z : ℕ) : Bool :=
  let ref := (2, c.reference)
  let Y := coeff c.D a hi x z ref
  let weights := c.atoms.map (coeff c.D a hi x z)
  let gap := (Y - weights.sum) * 2^B
  checkAtom c.D a hi x z ref && c.atoms.all (checkAtom c.D a hi x z) &&
    decide (weights.sum < Y) && decide (weights.sum * (hi-1) + gap < c.D) &&
    separated hi gap weights

theorem Cert.sound {n d m a hi B x z : ℕ} {l : List ℕ} {c : Cert}
    (h : Case n d m l) (hd : d ≤ hi) (hn : n < 2^B) (hb : Boost n d a x z)
    (hc : c.check a hi B x z = true) : False := by
  simp only [Cert.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨hr, ha⟩, hpos⟩, hsize⟩, hgap⟩ := hc
  obtain ⟨r, hrd, hrn, href⟩ := checkAtom_sound h hd hb hr
  refine no_residues hn hrd hrn href hpos hsize hgap ?_
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
  obtain ⟨t, ht, _, he⟩ := checkAtom_sound h hd hb (ha i hi)
  exact ⟨t, ht, he⟩

theorem plainBoost {n d m a : ℕ} {l : List ℕ} (h : Case n d m l)
    (ha : a ≤ m) : Boost n d a 0 0 := by
  intro p hp
  simp only [ite_self, Nat.add_zero]
  exact (floors_dvd _ _ hp).trans (h.lowDvd ha)

end Hickerson.Large
