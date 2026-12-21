module

public import Separated.Choose
public import Separated.Windows
public import Separated.Dual
public import Separated.Tail
public import Separated.Endgame
public import Separated.Packing
public import Separated.Tests
public import Power373.Spread
public import Power373.Prefix

@[expose] public section

/-! # Exclusion for products of intervals with a common pair -/

noncomputable section
open Real Finset Hickerson Power373
namespace Separated

variable {n : ℕ} {H : ℝ}

private theorem force (h : Big n H) (hw : Windows n H) {ds us}
    (rep : Product n ds us) {F : ℕ → ℝ} {j M : ℕ} {B : ℝ}
    (f : Wide n H F j M B) {r s : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hc : Cover n j r s) (hr' : 10 * B ≤ r) (hs' : 10 * B ≤ s) :
    (∀ t ∈ ds, t.2 < j) ∧ (∀ u ∈ us, u < M) := by
  obtain ⟨t, u, ht, hu, ht', hu', hb⟩ := large_windows h hw f
  obtain ⟨V, hv⟩ := wide_tail h M f.hM f.Mmax
  obtain ⟨_, sep⟩ := Separated.separate h f hv hr hs ht hu hc hb hr' hs' ht' hu'
  exact Separated.limits rep sep

theorem no_product (pair : PairBound) (h : Big n H) {ds us} (rep : Product n ds us) :
    False := by
  have hp := Power373.prefix pair h
  have hw := windows pair h
  have hub (r : ℕ) (hr : r.Prime) (hrb : r ∣ block n 2) : (r : ℝ) ≤ 10^10 * H := by
    by_contra! hr'
    have hc : Cover n 2 r r := fun _ _ hs _ => .inl (hrb.trans (common hs))
    have hbig : 10 * (10^9 * H) ≤ r := by linarith only [hr']
    obtain ⟨hshort, _⟩ := force h hw rep (wide_binary h) hr hr hc hbig hbig
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ rep.nonempty
    exact (hshort t ht).not_ge (rep.spans t ht).two
  obtain ⟨p,q,hp₀,hq₀,hpq,hp',hq',hd,hpb,hqb,he⟩ := spread pair h hub
  have f := wide_diff h hp₀ hq₀ hpq hp' hq' hd hpb hqb he
  have ph : (p : ℝ) ≤ 10^10 * H := (Nat.cast_le.mpr hpq.le).trans hq'
  obtain ⟨r,s,hr,hs,hr',hs',hc⟩ := medium_windows h hw hp' ph
  exact Separated.short_impossible h hp hw rep (force h hw rep f hr hs hc hr' hs').2

/-- Both lengths may vary, with arbitrary repetitions on both sides. -/
theorem exclude_of_pair (pair : PairBound) (h : Big n H)
    {xs ys : List ℕ} (hne : xs ≠ []) (hl : ∀ x ∈ xs, n ≤ x)
    (hr : ∀ y ∈ ys, 2 ≤ y ∧ y + 2 ≤ n) :
    (xs.map Nat.factorial).prod ≠ (ys.map Nat.factorial).prod := by
  intro eq
  obtain ⟨_, _, rep⟩ := Separated.pack h.hn hne hl hr eq
  exact no_product pair h rep

end Separated
