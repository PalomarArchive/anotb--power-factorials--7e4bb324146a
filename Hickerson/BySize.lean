module

public import Hickerson.Tiny
public import Hickerson.Transfer
public import Hickerson.Theta
public import Hickerson.Small
public import Hickerson.Large

@[expose] public section

/-!
After removing a largest factorial, d is the length of the remaining
consecutive block and m is the largest index among the factors left.
The only analytic input in this file is the estimate for one pair.
-/

namespace Hickerson

theorem bySize (hp : PairBound) (n d m : ℕ) (l : List ℕ)
    (h : Case n d m l) : Listed n d l := by
  rcases lt_or_ge n (2^20) with ht | hn
  · exact h.tiny ht
  rcases lt_or_ge m 128 with hm | hm
  · exact False.elim (h.small hn (h.smallBound hm hp) hm ((h.size hn).1 hm))
  · obtain ⟨hn', hd⟩ := (h.size hn).2 hm
    have ha := h.admissible hn' hm hd hp
    exact False.elim (h.large hm (ha.cutoff h.hd hm hd) hd ha)

end Hickerson
