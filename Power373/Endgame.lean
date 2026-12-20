module

public import Power373.Height
public import Power373.Packing
public import Power373.ValuationFactorial

@[expose] public section

/-! # Short blocks cannot pay for the initial prime

The support of the first two terms forces a prime r of size at least H/50.
Each factorial contributing one unit of r-adic order then contributes too
much logarithmic mass for a block of bounded length.
-/

noncomputable section
open Real Finset Hickerson
namespace Power373

variable {n : ℕ} {H : ℝ}

private theorem block_mono {j d : ℕ} (h : j ≤ d) : block n j ∣ block n d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Transfer.block_add]
  exact dvd_mul_right _ _

private theorem prime_bound {r : ℕ} (hr : r.Prime) (M : ℕ) (us : List ℕ)
    (hu : ∀ u ∈ us, u < M) (hd : r ∣ (us.map Nat.factorial).prod) : r < M := by
  induction us with
  | nil => exact (hr.not_dvd_one (by simpa using hd)).elim
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, hr.dvd_mul] at hd
    rcases hd with hd | hd
    · exact (hr.dvd_factorial.mp hd).trans_lt (hu a (by simp))
    · exact ih (fun u h => hu u (List.mem_cons_of_mem _ h)) hd

theorem bounded_blocks (h : Big n H) (hp : Prefix n H) {ds us : List ℕ}
    (rep : Pack n ds us) (hu : ∀ u ∈ us, u < ⌈10^40 * H⌉₊) :
    ∀ d ∈ ds, d < (10 : ℕ)^45 := by
  have hH : 1 ≤ H := by linarith only [h.high]
  have hj : (((10 : ℕ)^45 : ℕ) : ℝ) ≤ H^4 := by
    push_cast
    have h4 := pow_le_pow_right₀ hH (show 1 ≤ 4 by decide)
    rw [pow_one] at h4
    linarith only [h4, h.high]
  obtain ⟨r, hr, hd, hx⟩ := hp (10^45) (by decide) hj
  intro d hmem
  by_contra! hle
  have hdiv : r ∣ (us.map Nat.factorial).prod := by
    rw [← rep.eq]
    exact (hd.trans (block_mono hle)).trans (List.dvd_prod (List.mem_map_of_mem hmem))
  have hlt := Nat.lt_ceil.mp (prime_bound hr _ us hu hdiv)
  push_cast at hx
  linarith only [hH, hlt, hx]

private theorem fac_cost (h : Big n H) {r : ℕ} (hr : r.Prime) (hx : H / 50 ≤ (r : ℝ))
    (u : ℕ) :
    (10 : ℝ)^45 * H * v r u.factorial ≤ log (u.factorial : ℝ) := by
  have hH : 100 ≤ H := by linarith only [h.high]
  rcases lt_or_ge u r with hl | hl
  · rw [v_fac_zero hr hl, mul_zero]
    exact Real.log_nonneg (Nat.one_le_cast.mpr (Nat.factorial_pos u))
  have hr0 : 0 < (r : ℝ) := Nat.cast_pos.mpr hr.pos
  have hr1 : 0 < (r : ℝ) - 1 := by linarith only [hH, hx]
  have hu : 0 < (u : ℝ) := hr0.trans_le (Nat.cast_le.mpr hl)
  have lh : H ≤ 50 * (u : ℝ) := by linarith only [hx, (Nat.cast_le (α := ℝ)).mpr hl]
  have hlog : (10 : ℝ)^48 ≤ log u - 1 := by
    have ht := Real.log_le_log (by linarith : 0 < H) lh
    rw [Real.log_mul (by norm_num) hu.ne'] at ht
    linarith only [ht, Real.log_le_sub_one_of_pos (show (0 : ℝ) < 50 by norm_num), h.large]
  have hupper : ((10 : ℝ)^45 * H) / ((r : ℝ)-1) ≤ log u - 1 := by
    rw [div_le_iff₀ hr1]
    apply le_trans _ (mul_le_mul_of_nonneg_right hlog hr1.le)
    linarith only [hH, hx]
  have low := Real.log_le_log (by positivity) (Real.pow_div_factorial_le_exp u hu.le u)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_exp] at low
  calc
    _ ≤ (10 : ℝ)^45 * H * ((u : ℝ) / ((r : ℝ)-1)) :=
      mul_le_mul_of_nonneg_left (v_fac_upper hr u) (by positivity)
    _ = ((10 : ℝ)^45 * H / ((r : ℝ)-1)) * u := by ring
    _ ≤ (log u - 1) * u := mul_le_mul_of_nonneg_right hupper hu.le
    _ ≤ _ := by linarith only [low]

private theorem log_block (h : Big n H) {d : ℕ} (hd : 2*d ≤ n) :
    log (block n d : ℝ) ≤ d * H := by
  have hu : block n d ≤ n^d := calc
    _ ≤ ∏ _ ∈ range d, n := prod_le_prod fun i _ => Nat.sub_le n i
    _ = _ := by rw [prod_const, card_range]
  have hx : 0 < (block n d : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Transfer.block_ne (by omega)))
  have hl := Real.log_le_log hx (Nat.cast_le.mpr hu)
  rw [Nat.cast_pow, Real.log_pow, ← h.eq] at hl
  exact hl

theorem short_impossible (h : Big n H) (hp : Prefix n H) {ds us : List ℕ}
    (rep : Pack n ds us) (hu : ∀ u ∈ us, u < ⌈10^40 * H⌉₊) : False := by
  have hH : 2 ≤ H := by linarith only [h.high]
  have hpos : 0 < H := by linarith
  have hj : ((2 : ℕ) : ℝ) ≤ H^4 := by
    simpa only [Nat.cast_ofNat, pow_one] using
      (show (2 : ℝ)^1 ≤ H^4 from le_trans (by simpa using hH)
        (pow_le_pow_right₀ (by linarith : 1 ≤ H) (show 1 ≤ 4 by decide)))
  obtain ⟨r, hr, hd, hx⟩ := hp 2 le_rfl hj
  norm_num at hx
  let F := fun m : ℕ => log m - 10^45 * H * v r m
  refine impossible rep (F := F) ?_ ?_ ?_
  · intro a b ha hb
    unfold F
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast ha) (by exact_mod_cast hb),
      v_add r a b ha hb]
    ring
  · intro d hmem
    obtain ⟨hd₀, hn⟩ := rep.lengths d hmem
    have hlt : (d : ℝ) < 10^45 := by exact_mod_cast bounded_blocks h hp rep hu d hmem
    have hrv := v_one_of_dvd hr (Transfer.block_ne (by omega)) (hd.trans (block_mono hd₀))
    exact sub_neg.mpr ((log_block h hn).trans_lt
      ((mul_lt_mul_of_pos_right hlt hpos).trans_le
        (le_mul_of_one_le_right (by positivity) hrv)))
  · intro u _
    exact sub_nonneg.mpr (fac_cost h hr (by linarith only [hx]) u)

end Power373
