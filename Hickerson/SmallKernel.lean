module

public import Hickerson.Residues
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Small factorials in a short block

For each upper bound on the largest factorial, certify a finite table of
linear upper estimates for the size of a product P using its valuations
at 2, 3, and a third prime. After stratifying the orders at 2 and 3,
each row yields a large prime-power divisor of P. In a short block one
term supplies nearly the entire prime power.

For these few simultaneous residue constraints, use a certificate of the
identity ∑ Cᵢ ≡ 1 mod M, M ∣ Cᵢ qᵢ. This suffices even without assuming
that M is the product of the moduli. If there is a solution then
n ≡ ∑ Cᵢ rᵢ mod M for offsets 0 ≤ rᵢ < d. Every admissible choice of
offsets is checked by kernel reduction.
-/

namespace Hickerson.Small

open Finset

/-- Coefficients for the estimate 8 log₂(P) ≤ b v₂(P) + c v₃(P) + k vₚ(P). -/
structure Rule where
  p : ℕ
  b : ℕ
  c : ℕ
  k : ℕ

noncomputable def Rule.rhs (r : Rule) (P : ℕ) : ℕ :=
  r.b * P.factorization 2 + r.c * P.factorization 3 + r.k * P.factorization r.p

/-- A proposed valuation. Its accuracy is certified by divisibility alone. -/
def est (i p : ℕ) : ℕ := i / p + i / p^2 + i / p^3 + i / p^4 + i / p^5 + i / p^6

def Rule.check (r : Rule) (i : ℕ) : Bool :=
  let x := est i 2
  let y := est i 3
  let z := est i r.p
  decide (2^x ∣ i.factorial) && decide (3^y ∣ i.factorial) &&
  decide (r.p^z ∣ i.factorial) &&
  decide (i.factorial^8 ≤ 2^(r.b*x + r.c*y + r.k*z))

def profileCheck (cap : ℕ) (rows : List Rule) : Bool :=
  rows.all fun r => decide r.p.Prime && (List.range (cap+1)).all r.check

lemma Rule.check_sound {r : Rule} (hp : r.p.Prime) {i : ℕ} (hr : r.check i = true) :
    i.factorial^8 ≤ 2 ^ r.rhs i.factorial := by
  simp only [Rule.check, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨⟨hx, hy⟩, hz⟩, hpow⟩ := hr
  have hi := Nat.factorial_ne_zero i
  have h₂ := (Nat.prime_two.pow_dvd_iff_le_factorization hi).mp hx
  have h₃ := (Nat.prime_three.pow_dvd_iff_le_factorization hi).mp hy
  have hp' := (hp.pow_dvd_iff_le_factorization hi).mp hz
  exact hpow.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ h₂) (Nat.mul_le_mul_left _ h₃))
     (Nat.mul_le_mul_left _ hp')))

lemma Rule.mul (r : Rule) {P Q : ℕ} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    r.rhs (P * Q) = r.rhs P + r.rhs Q := by
  simp only [Rule.rhs, Nat.factorization_mul hP hQ, Finsupp.add_apply, Nat.mul_add]
  omega

lemma Rule.product {cap : ℕ} {r : Rule}
    (hr : ∀ i ≤ cap, i.factorial^8 ≤ 2 ^ r.rhs i.factorial)
    (l : List ℕ) (hl : ∀ i ∈ l, i ≤ cap) :
    (l.map Nat.factorial).prod ≠ 0 ∧
    (l.map Nat.factorial).prod^8 ≤ 2 ^ r.rhs (l.map Nat.factorial).prod := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, one_pow]
    exact ⟨one_ne_zero, Nat.succ_le_of_lt (Nat.pow_pos (by decide : 0 < 2))⟩
  | cons i l ih =>
    have ⟨h0,hh⟩ := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
    rw [List.map_cons, List.prod_cons, mul_pow, Rule.mul _ (Nat.factorial_ne_zero i) h0, pow_add]
    exact ⟨mul_ne_zero (Nat.factorial_ne_zero i) h0,
      Nat.mul_le_mul (hr i (hl i List.mem_cons_self)) hh⟩

lemma profile_sound {n d m cap A : ℕ} {l : List ℕ} {rows : List Rule}
    (h : Case n d m l) (hcap : m ≤ cap) (hlow : 2^A ≤ block n d ^ 8)
    (hc : profileCheck cap rows = true) : ∀ r ∈ rows, A ≤ r.rhs (block n d) := by
  intro r hr
  have hv := List.all_eq_true.mp hc r hr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hv
  have hf (i : ℕ) (hi : i ≤ cap) : i.factorial^8 ≤ 2 ^ r.rhs i.factorial :=
    Rule.check_sound hv.1 (hv.2 i (by omega))
  have hprod := (Rule.product hf l (fun i hi => (h.bounds i hi).2.trans hcap)).2
  rw [h.prod] at hprod
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hlow.trans hprod)

structure Entry where
  p : ℕ
  e : ℕ
  t : ℕ
  coeff : ℕ

def Entry.check (rows : List Rule) (A D u U v V M : ℕ) (w : Entry) : Bool :=
  decide w.p.Prime &&
  decide (¬w.p^(w.t+1) ∣ (D-1).factorial) &&
  decide (M ∣ w.coeff * w.p^w.e) &&
  (decide (w.p = 2 ∧ w.e + w.t ≤ u) ||
   decide (w.p = 3 ∧ w.e + w.t ≤ v) ||
   rows.any (fun r => decide (r.p = w.p ∧
     r.b * U + r.c * V + r.k * (w.e + w.t) < A + r.k)))

lemma Entry.sound {n d m A D u U v V M : ℕ} {l : List ℕ} {rows : List Rule}
    (h : Case n d m l) (hd : d ≤ D)
    (hrows : ∀ r ∈ rows, A ≤ r.rhs (block n d))
    (h2 : u ≤ (block n d).factorization 2) (h2' : (block n d).factorization 2 ≤ U)
    (h3 : v ≤ (block n d).factorization 3) (h3' : (block n d).factorization 3 ≤ V)
    {w : Entry} (hw : w.check rows A D u U v V M = true) :
    ∃ i < D, w.coeff * n ≡ w.coeff * i [MOD M] := by
  simp only [Entry.check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.any_eq_true] at hw
  obtain ⟨⟨⟨hp, ht⟩, hc⟩, H⟩ := hw
  have hv : w.e+w.t ≤ (block n d).factorization w.p := by
    rcases H with (⟨h₂, hu⟩ | ⟨h₃, hv⟩) | ⟨r, hr, hrp, hc'⟩
    · rw [h₂]
      exact hu.trans h2
    · rw [h₃]
      exact hv.trans h3
    by_contra! he
    have hz := Nat.mul_le_mul_left r.k (show (block n d).factorization w.p + 1 ≤ w.e+w.t from he)
    rw [Nat.mul_add, Nat.mul_one] at hz
    have hb := hrows r hr
    rw [Rule.rhs, hrp] at hb
    have hx := Nat.mul_le_mul_left r.b h2'
    have hy := Nat.mul_le_mul_left r.c h3'
    omega
  have hpow := (pow_dvd_pow w.p hv).trans (Nat.ordProj_dvd (block n d) w.p)
  have ht' : ¬ w.p^(w.t+1) ∣ (d-1).factorial :=
    fun H => ht (H.trans (Nat.factorial_dvd_factorial (Nat.sub_le_sub_right hd 1)))
  obtain ⟨i, hi, hiq⟩ := h.residue _ _ _ hp hpow ht'
  have hin := hi.trans_le ((Nat.le_add_left _ m).trans h.hnm)
  exact ⟨i, hi.trans_le hd, ((Nat.modEq_iff_dvd' hin.le).mpr hiq).symm.mul_left' w.coeff
    |>.of_dvd hc⟩

def avoid (D lo hi M : ℕ) : List Entry → ℕ → Bool
  | [], x => decide (x % M < lo) || decide (hi ≤ x % M)
  | w :: ws, x => (List.range D).all fun i => avoid D lo hi M ws (x + w.coeff * i)

lemma avoid_sound {D lo hi M n : ℕ} (hlo : lo ≤ n) (hhi : n < hi) (hM : hi ≤ M)
    (ws : List Entry) (hcoeff : ∀ w ∈ ws, ∃ i < D, w.coeff * n ≡ w.coeff * i [MOD M])
    (x : ℕ) (hav : avoid D lo hi M ws x = true)
    (heq : n ≡ x + (ws.map Entry.coeff).sum * n [MOD M]) : False := by
  induction ws generalizing x with
  | nil =>
    simp only [List.map_nil, List.sum_nil, zero_mul, add_zero, Nat.ModEq,
      Nat.mod_eq_of_lt (hhi.trans_le hM)] at heq
    simp only [avoid, Bool.or_eq_true, decide_eq_true_eq] at hav
    omega
  | cons w ws ih =>
    obtain ⟨i, hiD, hc⟩ := hcoeff w List.mem_cons_self
    rw [avoid, List.all_eq_true] at hav
    rw [List.map_cons, List.sum_cons, Nat.add_mul, ← Nat.add_assoc] at heq
    exact ih (fun y hy => hcoeff y (List.mem_cons_of_mem _ hy)) _
      (hav i (List.mem_range.mpr hiD)) (heq.trans ((hc.add_left x).add_right _))

structure Box where
  lastV : ℕ
  modulus : ℕ
  entries : List Entry

/-- Compact form of a CRT certificate. Its coefficients are still checked in full. -/
def mkBox (lastV : ℕ) (ws : List Entry) : Box :=
  let M := (ws.map fun w => w.p^w.e).prod
  ⟨lastV, M, ws.map fun w => { w with coeff := w.coeff * (M / w.p^w.e) }⟩

def Box.check (rows : List Rule) (A D lo hi u U v : ℕ) (b : Box) : Bool :=
  decide (hi ≤ b.modulus) &&
  decide ((b.entries.map Entry.coeff).sum ≡ 1 [MOD b.modulus]) &&
  b.entries.all (Entry.check rows A D u U v b.lastV b.modulus) &&
  avoid D lo hi b.modulus b.entries 0

lemma Box.sound {n d m A D lo hi u U v : ℕ} {l : List ℕ} {rows : List Rule}
    (h : Case n d m l) (hd : d ≤ D) (hlo : lo ≤ n) (hhi : n < hi)
    (hrows : ∀ r ∈ rows, A ≤ r.rhs (block n d))
    (h2 : u ≤ (block n d).factorization 2) (h2' : (block n d).factorization 2 ≤ U)
    (h3 : v ≤ (block n d).factorization 3) {b : Box}
    (h3' : (block n d).factorization 3 ≤ b.lastV)
    (hb : b.check rows A D lo hi u U v = true) : False := by
  simp only [Box.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hb
  obtain ⟨⟨⟨hM,hs⟩, hws⟩, hav⟩ := hb
  apply avoid_sound hlo hhi hM b.entries
    (fun w hw => Entry.sound h hd hrows h2 h2' h3 h3' (hws w hw)) 0 hav
  simpa using hs.symm.mul_right n

def chain {α : Type} (last : α → ℕ) (f : ℕ → α → Bool) (hi : ℕ) : ℕ → List α → Bool
  | lo, [] => decide (hi < lo)
  | lo, a::as => f lo a && chain last f hi (last a + 1) as

lemma chain_sound {α : Type} {last : α → ℕ} {f : ℕ → α → Bool} {hi lo x : ℕ}
    {xs : List α} (hc : chain last f hi lo xs = true) (hlo : lo ≤ x) (hhi : x ≤ hi) :
    ∃ a : α, ∃ y : ℕ, y ≤ x ∧ x ≤ last a ∧ f y a = true := by
  induction xs generalizing lo with
  | nil =>
    rw [chain, decide_eq_true_eq] at hc
    omega
  | cons a xs ih =>
    rw [chain, Bool.and_eq_true] at hc
    by_cases hx : x ≤ last a
    · exact ⟨a, lo, hlo, hx, hc.1⟩
    exact ih hc.2 (by omega)

structure Strip where
  lastU : ℕ
  boxes : List Box

def Strip.check (rows : List Rule) (A D lo hi vMax u : ℕ) (z : Strip) : Bool :=
  chain Box.lastV (Box.check rows A D lo hi u z.lastU) vMax 0 z.boxes

structure Profile where
  cap : ℕ
  rows : List Rule
  checked : profileCheck cap rows = true

structure Band where
  last : ℕ
  A : ℕ
  profile : Profile
  strips : List Strip

def Band.check (δ D b : ℕ) (z : Band) : Bool :=
  let lo := 2^b
  let hi := 2^(z.last+1)
  decide (D ≤ lo) &&
  decide (2^z.A ≤ (lo-(D-1))^(δ*8)) &&
  (decide (127 ≤ z.profile.cap) || decide (hi^D < (z.profile.cap+1).factorial)) &&
  decide (¬2^(est (D-1) 2 + 1) ∣ (D-1).factorial) &&
  decide (¬3^(est (D-1) 3 + 1) ∣ (D-1).factorial) &&
  chain Strip.lastU (Strip.check z.profile.rows z.A D lo hi (z.last + est (D-1) 3))
    (z.last + est (D-1) 2) 0 z.strips

lemma block_lo {n d m δ D lo A : ℕ} {l : List ℕ} (_h : Case n d m l)
    (hδ : δ ≤ d) (hd : d ≤ D) (hlo : lo ≤ n) (hD : D ≤ lo)
    (hA : 2^A ≤ (lo-(D-1))^(δ*8)) : 2^A ≤ block n d ^ 8 := by
  have hD' : 0 < lo - (D-1) := by have := _h.hd; omega
  have hbase : (lo-(D-1))^d ≤ block n d := by
    have hprod : (∏ _i ∈ range d, (lo-(D-1))) ≤ block n d := by
      refine prod_le_prod fun i hi => ?_
      have := mem_range.mp hi
      omega
    simpa only [prod_const, card_range] using hprod
  rw [pow_mul] at hA
  exact hA.trans (Nat.pow_le_pow_left ((Nat.pow_le_pow_right hD' hδ).trans hbase) _)

lemma cap_hi {n d m cap D hi : ℕ} {l : List ℕ} (h : Case n d m l) (hd : d ≤ D)
    (hm : m < 128) (hhi : n < hi)
    (hb : 127 ≤ cap ∨ hi^D < (cap+1).factorial) : m ≤ cap := by
  rcases hb with hb | hb
  · omega
  by_contra! hcm
  have hdf := h.lowDvd hcm
  have hne : 0 < block n d := Finset.prod_pos fun i hi => by
    have := mem_range.mp hi
    have := h.hnm
    omega
  have hup : block n d ≤ ∏ _i ∈ range d, hi := by
    refine prod_le_prod fun i _ => ?_
    omega
  simp only [prod_const, card_range] at hup
  exact (lt_irrefl _) (hb.trans_le ((Nat.le_of_dvd hne hdf).trans
      (hup.trans (Nat.pow_le_pow_right (by omega) hd))))

lemma val_hi {n d m D p B : ℕ} {l : List ℕ} (h : Case n d m l) (hd : d ≤ D)
    (hp : p.Prime) (hn : n < 2^(B+1)) (ht : ¬p^(est (D-1) p + 1) ∣ (D-1).factorial) :
    (block n d).factorization p ≤ B + est (D-1) p := by
  have hdn := (Nat.le_add_left d m).trans h.hnm
  obtain ⟨i, hi, hiq⟩ := block_factorization_bound (by have := h.hd; omega) hdn hp
  have hl : (n-i).factorization p ≤ B := by
    by_contra! hbad
    have hlow := (Nat.pow_le_pow_left hp.two_le (B+1)).trans
      ((Nat.pow_le_pow_right hp.pos hbad).trans
        (Nat.le_of_dvd (by omega : 0 < n-i) (Nat.ordProj_dvd (n-i) p)))
    omega
  have hfact : (d-1).factorial.factorization p ≤ est (D-1) p := by
    by_contra! hbad
    exact ht (((pow_dvd_pow p hbad).trans (Nat.ordProj_dvd (d-1).factorial p)).trans
       (Nat.factorial_dvd_factorial (Nat.sub_le_sub_right hd 1)))
  exact hiq.trans (Nat.add_le_add hl hfact)

lemma Band.sound {n d m δ D b : ℕ} {l : List ℕ}
    (h : Case n d m l) (hδ : δ ≤ d) (hd : d ≤ D) (hm : m < 128)
    (hlo : 2^b ≤ n) {z : Band} (hhi : n < 2^(z.last+1))
    (hb : z.check δ D b = true) : False := by
  simp only [Band.check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨hD,hA⟩, hcap⟩, ht2⟩, ht3⟩, hstrips⟩ := hb
  have hrows := profile_sound h (cap_hi h hd hm hhi hcap) (block_lo h hδ hd hlo hD hA)
    z.profile.checked
  have hu := val_hi h hd Nat.prime_two hhi ht2
  have hv := val_hi h hd Nat.prime_three hhi ht3
  obtain ⟨s, u, hx, hX, hs⟩ := chain_sound hstrips (Nat.zero_le _) hu
  obtain ⟨a, v, hy, hY, ha⟩ := chain_sound hs (Nat.zero_le _) hv
  exact Box.sound h hd hlo hhi hrows hx hX hy hY ha

def verify (δ D first last : ℕ) (zs : List Band) : Bool :=
  chain Band.last (Band.check δ D) (last - 1) first zs

lemma reject {δ D first last : ℕ} {zs : List Band} (ok : verify δ D first last zs = true)
    {n d m : ℕ} {l : List ℕ} (h : Case n d m l) (hδ : δ ≤ d) (hd : d ≤ D)
    (hm : m < 128) (hlo : 2^first ≤ n) (hhi : n < 2^last) : False := by
  have hn : n ≠ 0 := (lt_of_lt_of_le (Nat.pow_pos (show 0 < 2 by decide)) hlo).ne'
  have h0 := Nat.le_log_of_pow_le (by decide : 1 < 2) hlo
  have h1 := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hn).mpr hhi
  obtain ⟨z, b, hb, hz, hc⟩ := chain_sound ok h0 (Nat.le_sub_one_of_lt h1)
  exact Band.sound h hδ hd hm (Nat.pow_le_of_le_log hn hb)
    ((Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hn).mp (Nat.lt_succ_of_le hz)) hc

/-- A closed interval of block lengths and a half-open range of bit lengths. -/
def Done (δ D a b : ℕ) : Prop :=
  ∀ {n d m : ℕ} {l : List ℕ}, Case n d m l → δ ≤ d → d ≤ D → m < 128 →
    2^a ≤ n → n < 2^b → False

lemma Done.merge {δ D a b c : ℕ} (h₀ : Done δ D a b) (h₁ : Done δ D b c) :
    Done δ D a c := by
  intro n d m l h hδ hd hm hlo hhi
  by_cases hb : n < 2^b
  · exact h₀ h hδ hd hm hlo hb
  exact h₁ h hδ hd hm (Nat.le_of_not_lt hb) hhi

end Hickerson.Small
