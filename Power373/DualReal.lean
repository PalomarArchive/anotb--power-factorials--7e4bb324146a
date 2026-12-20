module

public import Power373.Base

@[expose] public section

/-! # Real inequalities for the two auxiliary primes

The three subtraction coefficients sum to one. In the long-block estimate,
the second prime and the tail together save at least ten units of B after
multiplication by one million. The remaining errors cost fewer than four.
-/

noncomputable section
namespace Power373.Dual

/-- The arguments R and S include the factors r and s. -/
def form (f R S T : ℝ) : ℝ := f - R / 2 - S / 10^6 - 499999 * T / 10^6

lemma form_add (f g R R' S S' T T' : ℝ) :
    form (f + g) (R + R') (S + S') (T + T') = form f R S T + form g R' S' T' := by
  unfold form
  ring

lemma form_early {f R S T : ℝ} (hf : f ≤ 0) (hr : 0 ≤ R) (hs : 0 ≤ S) (ht : 0 ≤ T) :
    form f R S T ≤ 0 := by
  unfold form
  linarith only [hf, hr, hs, ht]

lemma size {H M B p : ℝ} (hH : 10^6 ≤ H) (hm : H ≤ M)
    (hmB : 10^6 * M ≤ B) (hp : 10 * B ≤ p) :
    M ≤ p ∧ 100000 * H ≤ p - 1 := by
  constructor <;> linarith only [hH, hm, hmB, hp]

lemma second_size {H B s : ℝ} (hH : 10^6 ≤ H) (hb : 0 < B)
    (hs : B * H / 2000 ≤ s) : 20 * B ≤ s := by
  linarith only [hs, hb, mul_le_mul_of_nonneg_left hH hb.le]

/-- Legendre's upper estimate, after multiplying by the auxiliary prime. -/
lemma scaled {H p u x : ℝ} (hH : 0 < H) (hu : 0 ≤ u)
    (hp : 100000 * H ≤ p - 1) (hx : x ≤ u / (p - 1)) :
    p * x ≤ u + u / (100000 * H) := by
  have hp₁ : 0 < p - 1 := lt_of_lt_of_le (by positivity) hp
  have hp₀ : 0 < p := by linarith only [hp₁]
  calc
    _ ≤ p * (u / (p - 1)) := mul_le_mul_of_nonneg_left hx hp₀.le
    _ = u + u / (p - 1) := by field_simp; ring
    _ ≤ _ := by linarith only [div_le_div_of_nonneg_left hu (by positivity) hp]

lemma near {H u f R S T : ℝ} (hH : 10^6 ≤ H) (hu : 0 < u)
    (hf : (9/10 : ℝ) * u ≤ f)
    (hr : R ≤ u + u / (100000 * H)) (hs : S ≤ u + u / (100000 * H))
    (ht : T ≤ u / 100) : 0 < form f R S T := by
  have hlim : u / (100000 * H) ≤ u / 100000 :=
    div_le_div_of_nonneg_left hu.le (by norm_num) (by linarith only [hH])
  unfold form
  linarith only [hf, hr, hs, ht, hu, hlim]

lemma far {H u f R S T : ℝ} (hH : 0 < H) (hu : 0 < u)
    (hf : (1 - 1 / (10000 * H)) * u ≤ f)
    (hr : R ≤ u + u / (100000 * H)) (hs : S ≤ u + u / (100000 * H))
    (ht : T ≤ (1 - 1 / (100 * H)) * u) : 0 < form f R S T := by
  have hε : 0 < u / (100000 * H) := by positivity
  have hf' : u - 10 * (u / (100000 * H)) ≤ f := by
    refine le_trans (le_of_eq ?_) hf
    field_simp
    ring
  have ht' : T ≤ u - 1000 * (u / (100000 * H)) := by
    refine ht.trans (le_of_eq ?_)
    field_simp
    ring
  unfold form
  linarith only [hf', hr, hs, ht', hε]

lemma short {d B f R S T : ℝ} (hb : 0 < B) (hd : d ≤ B)
    (hf : f ≤ d + B / 10^6) (hr : 10 * B ≤ R) (hs : 0 ≤ S) (ht : 0 ≤ T) :
    form f R S T < 0 := by
  unfold form
  linarith only [hb, hd, hf, hr, hs, ht]

/-- Before d reaches s/2 use S ≥ s. Beyond s/2 use S ≥ d - B and
the gain d / (10 H) in the lower bound for the tail. -/
lemma long_saving {d B H s S : ℝ} (hH : 10^6 ≤ H) (hb : 0 < B) (hd : 0 ≤ d)
    (hs : B * H / 2000 ≤ s) (hs₁ : s ≤ S) (hs₂ : d - B ≤ S) :
    10 * B ≤ S - d + 499999 * (d / (10 * H)) := by
  have hH₀ : 0 < H := by linarith only [hH]
  rcases le_total d (s / 2) with hsmall | hlarge
  · have hdiv : 0 ≤ d / (10 * H) := by positivity
    linarith only [second_size hH hb hs, hs₁, hsmall, hdiv]
  · have hdiv : B / 40000 ≤ d / (10 * H) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [hlarge, hs]
    linarith only [hdiv, hs₂, hb]

lemma long {d j M B H s f R S T : ℝ} (hH : 10^6 ≤ H) (hb : 0 < B)
    (hd : 0 ≤ d) (hj : 10^6 * j ≤ B) (hm : 10^6 * M ≤ B)
    (hs : B * H / 2000 ≤ s) (hf : f ≤ d + B / 10^6)
    (hr : d - j ≤ R) (hs₁ : s ≤ S) (hs₂ : d - B ≤ S)
    (ht : d + d / (10 * H) - 4 * M ≤ T) : form f R S T < 0 := by
  have hsave := long_saving hH hb hd hs hs₁ hs₂
  unfold form
  linarith only [hb, hj, hm, hf, hr, ht, hsave]

end Power373.Dual
