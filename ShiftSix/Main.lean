module

public import ShiftSix.Global
public import Hickerson.Spectral

@[expose] public section

/-! # Six integer translates, using the verified spectral theorem -/

namespace Hickerson.Six

noncomputable section
set_option autoImplicit false

open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open scoped OAI.NumberTheory.Beal.Cyclic

/-- Appendix J (1). The six factors are z-30, z, z+6, z+10, z+15, z+30.
Only the primes at least seven, counted without multiplicity, enter the sum.
One need only assume positivity of the smallest factor and the upper bound
on the largest factor. -/
theorem six {z n : ℕ} (hz : 30 < z) (hn : z + 30 ≤ n) (h : 10 ≤ log n) :
    47 / 100 * log (((z - 30) * z * (z + 6) * (z + 10) * (z + 15) * (z + 30) : ℕ) : ℝ) ≤
    2 * log n + 8 + 47 / 100 *
      ∑ p ∈ ((z - 30) * z * (z + 6) * (z + 10) * (z + 15) * (z + 30)).primeFactors.filter
        (fun p => 7 ≤ p), Real.log p :=
  bound_of_global (global_of_spectral @Spectral.inequality localBridge) hz hn h

end

end Hickerson.Six
