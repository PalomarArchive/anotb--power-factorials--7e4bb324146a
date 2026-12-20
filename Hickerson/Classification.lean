module

public import Hickerson.BySize
public import Hickerson.Spectral

@[expose] public section

namespace Hickerson

/-- The complete classification after cancelling the largest factorial. -/
theorem allCases : ∀ n d m l, Case n d m l → Listed n d l :=
  bySize pair

end Hickerson
