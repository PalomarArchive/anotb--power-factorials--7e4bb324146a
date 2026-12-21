module

public import ShiftPair.Exceptional
public import Hickerson.Spectral

@[expose] public section

/-!
The coprime inequality, the two-offset estimate, and the two-prime bound.
This is the only module of ShiftPair importing the full proof of the global inequality.
-/

namespace Hickerson.ShiftPair
noncomputable section
set_option autoImplicit false

open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

/-- The cyclic height inequality obtained as in OAI.NumberTheory.Beal.Main. -/
theorem spectral_input : Global Shape.Local :=
  global_of_spectral @Spectral.inequality localBridge

/-- Appendix J §3, equation (P), for all distinct positive coprime arguments. -/
theorem coprime (U V : ℕ) (hU : 0 < U) (hV : 0 < V) (hne : U ≠ V) (cop : Nat.Coprime U V) :
    let C := ((U : ℤ) - V).natAbs
    47 / 100 * log ((U * V : ℕ) : ℝ) ≤
      height U C + height V C + 2 * spectralConstant + 4 * log 2 + 3 * log 3 +
        2 * log C + pairLoss (U * V) :=
  coprime_of_global spectral_input U V hU hV hne cop

/-- The version for any two distinct positive integers up to n and H ≥ max(27, log n). -/
theorem integers {a b n : ℕ} {H : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) (han : a ≤ n) (hbn : b ≤ n)
    (hH : 27 ≤ H) (hn : log n ≤ H) :
    let g := a.gcd b
    47 / 100 * log (((a * b : ℕ) : ℝ) / (g : ℝ) ^ 2) ≤
      2 / 3 * H + 12 + 2 * log (|(a : ℝ) - b| / g) + 1304 / 1000 * log (radical (a * b)) :=
  integers_of_global spectral_input ha hb hne han hbn hH hn

/-- Appendix K §3, equation (5). Both offsets may be as large as (log n)^4. -/
theorem offsets (n i j : ℕ)
    (hH : (1000000 : ℝ) ≤ log n)
    (hi : (i : ℝ) ≤ (log n) ^ 4) (hj : (j : ℝ) ≤ (log n) ^ 4) (hne : i ≠ j) :
    let a := n - i
    let b := n - j
    let g := a.gcd b
    47 / 100 * log (((a * b : ℕ) : ℝ) / (g : ℝ) ^ 2) ≤
      2 / 3 * log n + 12 + 2 * log (|(i : ℝ) - j| / g) +
        1304 / 1000 * log (radical (a * b)) :=
  offsets_of_global spectral_input n i j hH hi hj hne

/-- Pointwise comparison for two primes and any two offsets, coinciding or distinct. -/
theorem orders {n p q i j : ℕ}
    (hH : (1000000 : ℝ) ≤ log n) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp' : (p : ℝ) ≤ 2 * log n) (hq' : (q : ℝ) ≤ 2 * log n)
    (hi : (i : ℝ) ≤ (log n) ^ 4) (hj : (j : ℝ) ≤ (log n) ^ 4) :
    (padicValNat p (n - i) : ℝ) * log p + (padicValNat q (n - j) : ℝ) * log q <
      1791 / 1000 * log n :=
  orders_of_global spectral_input hH hp hq hpq hp' hq' hi hj

/-- Appendix K §3. Two distinct primes cannot both have a large maximal height fraction. -/
theorem alpha_pair {n p q : ℕ}
    (hH : (1000000 : ℝ) ≤ log n) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp' : (p : ℝ) ≤ 2 * log n) (hq' : (q : ℝ) ≤ 2 * log n) :
    alpha n p + alpha n q < 1791 / 1000 :=
  alpha_pair_of_global spectral_input hH hp hq hpq hp' hq'

/-- Equation (6) follows from the binary order lower bound (2) of Appendix K §2. -/
theorem at_most_one {n Q : ℕ} (hH : (1000000 : ℝ) ≤ log n) (h₂ : BinaryPeak n Q) :
    Set.Subsingleton {p : ℕ | p.Prime ∧ p ≠ 2 ∧ (p : ℝ) ≤ 2 * log n ∧ beta n Q < alpha n p} :=
  exceptional_of_global spectral_input hH h₂

end
end Hickerson.ShiftPair
