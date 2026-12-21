module

public import Separated.Windows
public import Separated.Packing
public import Power373.ValuationFactorial

@[expose] public section

/-! # Excluding a product supported on small factorials

Either window prime of a long block would occur on the factorial side.
For short blocks a single prime divides every block through the common pair.
The endpoints may reach twice n, so we allow twice the logarithmic cost.
-/

noncomputable section
open Real Finset Hickerson Power373
namespace Separated

variable {n : ℕ} {H : ℝ}

private theorem prime_bound {r M : ℕ} (hr : r.Prime) (us : List ℕ)
    (hu : ∀ u ∈ us, u < M) (hd : r ∣ (us.map Nat.factorial).prod) : r < M := by
  induction us with
  | nil => exact (hr.not_dvd_one (by simpa using hd)).elim
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, hr.dvd_mul] at hd
    rcases hd with hd | hd
    · exact (hr.dvd_factorial.mp hd).trans_lt (hu a (by simp))
    · exact ih (fun u h => hu u (List.mem_cons_of_mem _ h)) hd

theorem bounded_blocks (h : Big n H) (hw : Windows n H) {ds us}
    (rep : Product n ds us) (hu : ∀ u ∈ us, u < ⌈10^40 * H⌉₊) :
    ∀ t ∈ ds, t.2 < (10 : ℕ)^45 := by
  have hH : 1 ≤ H := by linarith only [h.high]
  have hj : (((10 : ℕ)^45 : ℕ) : ℝ) ≤ H^4 := by
    push_cast
    have h4 := pow_le_pow_right₀ hH (show 1 ≤ 4 by decide)
    rw [pow_one] at h4
    linarith only [h4, h.high]
  obtain ⟨r, s, hr, hs, hr₀, hs₀, cover⟩ := hw (10^45) (by decide) hj
  intro t ht
  by_contra! hlong
  have hd : val t ∣ (us.map Nat.factorial).prod := by
    rw [← rep.eq]
    exact List.dvd_prod (List.mem_map_of_mem ht)
  have small (p : ℕ) (hp : p.Prime) (hdiv : p ∣ val t) : (p : ℝ) < 10^40 * H :=
    Nat.lt_ceil.mp (prime_bound hp us hu (hdiv.trans hd))
  push_cast at hr₀ hs₀
  rcases cover t.1 t.2 (rep.spans t ht) hlong with hr' | hs'
  · linarith only [hH, hr₀, small r hr hr']
  · linarith only [hH, hs₀, small s hs hs']

private theorem fac_cost (h : Big n H) {r : ℕ} (hr : r.Prime) (hx : H / 50 ≤ (r : ℝ))
    (u : ℕ) :
    2 * 10^45 * H * v r u.factorial ≤ log (u.factorial : ℝ) := by
  have hH : 100 ≤ H := by linarith only [h.high]
  rcases lt_or_ge u r with hl | hl
  · rw [v_fac_zero hr hl, mul_zero]
    exact Real.log_nonneg (Nat.one_le_cast.mpr (Nat.factorial_pos u))
  have hr0 : 0 < (r : ℝ) := Nat.cast_pos.mpr hr.pos
  have hr1 : 0 < (r : ℝ) - 1 := by linarith only [hH, hx]
  have hu : 0 < (u : ℝ) := hr0.trans_le (Nat.cast_le.mpr hl)
  have lh : H ≤ 50 * (u : ℝ) := by linarith only [hx, (Nat.cast_le (α := ℝ)).mpr hl]
  have hlog : (10 : ℝ)^48 ≤ log u - 1 := by
    have ht := Real.log_le_log (by linarith only [hH] : 0 < H) lh
    rw [Real.log_mul (by norm_num) hu.ne'] at ht
    linarith only [ht, Real.log_le_sub_one_of_pos (show (0 : ℝ) < 50 by norm_num), h.large]
  have hupper : (2 * 10^45 * H) / ((r : ℝ) - 1) ≤ log u - 1 := by
    rw [div_le_iff₀ hr1]
    apply le_trans _ (mul_le_mul_of_nonneg_right hlog hr1.le)
    linarith only [hH, hx]
  have low := Real.log_le_log (by positivity) (Real.pow_div_factorial_le_exp u hu.le u)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_exp] at low
  calc
    _ ≤ 2 * 10^45 * H * ((u : ℝ) / ((r : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left (v_fac_upper hr u) (by positivity)
    _ = (2 * 10^45 * H / ((r : ℝ) - 1)) * u := by ring
    _ ≤ (log u - 1) * u := mul_le_mul_of_nonneg_right hupper hu.le
    _ ≤ _ := by linarith only [low]

private theorem log_block (h : Big n H) {k d : ℕ} (hs : Span n k d) :
    log (block k d : ℝ) ≤ 2 * (d : ℝ) * H := by
  have hu : block k d ≤ (2*n)^d := calc
    _ ≤ ∏ _ ∈ range d, 2*n := prod_le_prod fun i _ => (Nat.sub_le k i).trans hs.right.le
    _ = _ := by rw [prod_const, card_range]
  have hx : 0 < (block k d : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Transfer.block_ne (by have := hs.length; omega)))
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by have := h.hn; omega)
  have hl := Real.log_le_log hx (Nat.cast_le.mpr hu)
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) hn.ne', ← h.eq] at hl
  have hsmall : log 2 + H ≤ 2 * H := by
    linarith only [h.high, Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  exact hl.trans ((mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg d)).trans_eq (by ring))

/-- With all remaining factorial indices small, the common pair forces a contradiction. -/
theorem short_impossible (h : Big n H) (hp : Prefix n H) (hw : Windows n H) {ds us}
    (rep : Product n ds us) (hu : ∀ u ∈ us, u < ⌈10^40 * H⌉₊) : False := by
  have hH : 2 ≤ H := by linarith only [h.high]
  have hpos : 0 < H := by linarith only [hH]
  have hj : ((2 : ℕ) : ℝ) ≤ H^4 := by
    simpa only [Nat.cast_ofNat, pow_one] using
      (show (2 : ℝ)^1 ≤ H^4 from le_trans (by simpa using hH)
        (pow_le_pow_right₀ (by linarith only [hH] : 1 ≤ H) (show 1 ≤ 4 by decide)))
  obtain ⟨r, hr, hd, hx⟩ := hp 2 le_rfl hj
  norm_num at hx
  let F := fun m : ℕ => log m - 2 * 10^45 * H * v r m
  refine Separated.impossible rep (F := F) ?_ ?_ ?_
  · intro a b ha hb
    unfold F
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast ha) (by exact_mod_cast hb),
      v_add r a b ha hb]
    ring
  · intro t ht
    have hs := rep.spans t ht
    have hlt : (t.2 : ℝ) < 10^45 := by exact_mod_cast bounded_blocks h hw rep hu t ht
    have hv := v_one_of_dvd hr (Transfer.block_ne (by have := hs.length; omega))
      (hd.trans (common hs))
    have hlen := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt (by norm_num : (0 : ℝ) < 2)) hpos
    exact sub_neg.mpr ((log_block h hs).trans_lt
      (hlen.trans_le (le_mul_of_one_le_right (by positivity) hv)))
  · intro u _
    exact sub_nonneg.mpr (fac_cost h hr (by linarith only [hx]) u)


end Separated
