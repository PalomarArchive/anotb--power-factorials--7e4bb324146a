module

public import Hickerson.LargeTable

@[expose] public section

namespace Hickerson

open Large

/-- All remaining second-largest indices at least 128 are excluded by 107
intervals of integer certificates. -/
theorem Case.large {n d m : ℕ} {l : List ℕ} (hc : Case n d m l)
    (hm : 128 ≤ m) (hcut : m < 4096) (hd : d ≤ Nat.log2 m + 1)
    (hadm : Admissible n d m) : False := by
  have hl : m.log2 < 12 := (Nat.log2_lt (by omega : m ≠ 0)).mpr hcut
  have hd2 := hc.hd
  by_cases h : d ≤ 2
  · exact cover_sound hc hadm hcut hd2 h (by decide) 128 le_rfl hm rows2 rows2_checked
  by_cases h' : d ≤ 4
  · exact cover_sound hc hadm hcut (show 3 ≤ d by omega) h' (by decide) 128 le_rfl hm
      rows3 rows3_checked
  exact cover_sound hc hadm hcut (show 5 ≤ d by omega) (show d ≤ 12 by omega) (by decide)
    128 le_rfl hm rows5 rows5_checked


end Hickerson
