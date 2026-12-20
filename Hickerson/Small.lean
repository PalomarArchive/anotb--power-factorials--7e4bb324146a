module

public import Hickerson.SmallData2
public import Hickerson.SmallData3
public import Hickerson.SmallData4
public import Hickerson.SmallData5
public import Hickerson.SmallData7

@[expose] public section

namespace Hickerson

/-- No products of factorials of orders at most 127 occur in this range.
The only global inputs are the given bounds on n and on block length. -/
theorem Case.small {n d m : ℕ} {l : List ℕ} (h : Case n d m l)
    (hn : 2^20 ≤ n) (hub : n < 2^1350) (hm : m < 128) (hd : d ≤ 9) : False := by
  have hδ := h.hd
  by_cases h₂ : d ≤ 2
  · exact Small.done2 h hδ h₂ hm hn hub
  by_cases h₃ : d ≤ 3
  · exact Small.done3 h (by omega) h₃ hm hn hub
  by_cases h₄ : d ≤ 4
  · exact Small.done4 h (by omega) h₄ hm hn hub
  by_cases h₆ : d ≤ 6
  · exact Small.done5 h (by omega) h₆ hm hn hub
  exact Small.done7 h (by omega) hd hm hn hub

end Hickerson
