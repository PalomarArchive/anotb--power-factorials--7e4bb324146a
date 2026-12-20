module

public import Hickerson.SpectralPair
public import OAI.NumberTheory.Beal.SpectralBound.Inequality
public import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
public import OAI.NumberTheory.Beal.Cyclic.Bridge

@[expose] public section

/-!
The only use of the full spectral proof. The three imports above come
from OpenAI's math repository at d8a83e95f2784780115951f4e26343f0de305676.
The parent input is constructed as in OAI.NumberTheory.Beal.Main.
-/

namespace Hickerson

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

/-- The consecutive pair estimate with the integer loss table from Hickerson.Basic. -/
theorem pair (X : ℕ) (hX : 2 ≤ X) (hlog : 27 ≤ Real.log ((X - 1 : ℕ) : ℝ)) :
    (41 / 300 : ℝ) * Real.log ((X * (X - 1) : ℕ) : ℝ) ≤
      10 + ∑ p ∈ (Finset.range (X + 1)).filter (fun p => 5 ≤ p ∧ p.Prime),
        ((loss (padicValNat p (X * (X - 1))) : ℝ) / 1000) * Real.log p :=
  PairEst.pair_of_global (global_of_spectral @Spectral.inequality localBridge) X hX hlog

end Hickerson
