module

public import Power373.Dual
public import Power373.Tail
public import Power373.Tests
public import Power373.Prefix
public import Power373.Spread
public import Power373.Endgame

@[expose] public section

/-! # Two separating inequalities for a mixture of arbitrary blocks

First bound every prime dividing the common two-term prefix. Then separate
two of those primes with identical multiplicity. The second inequality
restricts the remaining factorials, enabling the short-block argument.
-/

noncomputable section
open Real Finset Hickerson
namespace Power373

variable {n : ℕ} {H : ℝ}

private theorem force (h : Big n H) (hp : Prefix n H) {ds us : List ℕ}
    (rep : Pack n ds us) {F : ℕ → ℝ} {j M : ℕ} {B : ℝ}
    (t : Test n H F j M B) {r : ℕ} (hr : r.Prime) (hdiv : r ∣ block n j)
    (hlarge : 10 * B ≤ r) :
    (∀ d ∈ ds, d < j) ∧ (∀ u ∈ us, u < M) := by
  obtain ⟨s, hs, hsB, hs'⟩ := next_prime h hp t
  obtain ⟨V, hv⟩ := tail_exists h M t.hM t.Mmax
  obtain ⟨_, sep⟩ := separate h t hv hr hs hdiv hsB hlarge hs'
  exact limits rep sep

theorem uniform_impossible (pair : PairBound) (h : Big n H) {ds us : List ℕ}
    (rep : Pack n ds us) : False := by
  have hp := Power373.prefix pair h
  have hub (r : ℕ) (hr : r.Prime) (hrb : r ∣ block n 2) : (r : ℝ) ≤ 10^10 * H := by
    by_contra! hr'
    have ht := binary_test h
    obtain ⟨hshort, _⟩ := force h hp rep ht hr hrb (by linarith only [hr'])
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ rep.nonempty
    exact (hshort d hd).not_ge (rep.lengths d hd).1
  obtain ⟨p,q,hp₀,hq₀,hpq,hp',hq',hd,hpb,hqb,he⟩ := spread pair h hub
  have ht := diff_test h hp₀ hq₀ hpq hp' hq' hd hpb hqb he
  have ph : (p : ℝ) ≤ 10^10 * H := (Nat.cast_le.mpr hpq.le).trans hq'
  obtain ⟨r, hr, hrb, hr'⟩ := second_prime h hp hp₀ hp' ph
  exact short_impossible h hp rep (force h hp rep ht hr hrb hr').2

theorem exclude_of_pair (pair : PairBound) (h : Big n H) {e : ℕ} (he : 0 < e)
    (l : List ℕ) (hl : ∀ u ∈ l, 2 ≤ u ∧ u + 2 ≤ n) :
    n.factorial ^ e ≠ (l.map Nat.factorial).prod := by
  intro eq
  obtain ⟨_, _, rep⟩ := pack h.hn he hl eq
  exact uniform_impossible pair h rep

end Power373
