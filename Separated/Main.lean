module

public import Separated.Combine
public import Hickerson.Spectral

@[expose] public section

/-! # A uniform bound for two separated lists of factorials -/

noncomputable section
open Real Finset Hickerson Power373
namespace Separated

variable {n : ℕ} {H : ℝ}

/-- Uniform exclusion without any bounds on either length or any multiplicity. -/
theorem exclude (n : ℕ) (hn : 4 ≤ n) (hh : (10 : ℝ)^100 ≤ log (log n))
    (xs ys : List ℕ) (hne : xs ≠ []) (hl : ∀ x ∈ xs, n ≤ x)
    (hr : ∀ y ∈ ys, 2 ≤ y ∧ y + 2 ≤ n) :
    (xs.map Nat.factorial).prod ≠ (ys.map Nat.factorial).prod :=
  Separated.exclude_of_pair Hickerson.pair (big_of_log hn hh) hne hl hr

private theorem transfer {xs ys : List ℕ} (hys : ys ≠ [])
    (hy : ∀ y ∈ ys, 2 ≤ y) (gap : ∀ x ∈ xs, ∀ y ∈ ys, y + 2 ≤ x)
    (eq : (xs.map Nat.factorial).prod = (ys.map Nat.factorial).prod)
    (x : ℕ) (hx : x ∈ xs) : x < 2 * ys.max hys := by
  have hy' := List.max_mem hys
  have hmx := gap x hx _ hy'
  have h₀ := hy _ hy'
  obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (x/2) (by omega)
  have dvd : p ∣ (ys.map Nat.factorial).prod := by
    rw [← eq]
    exact (hp.dvd_factorial.mpr (show p ≤ x by omega)).trans
      (List.dvd_prod (List.mem_map_of_mem hx))
  obtain ⟨y, hmem, hpy⟩ :=
    hp.prime.exists_mem_multiset_map_dvd (s := (ys : Multiset ℕ)) (f := Nat.factorial) dvd
  have h1 := hp.dvd_factorial.mp hpy
  have h2 : y ≤ ys.max hys := List.le_max_of_mem (show y ∈ ys from hmem)
  omega

/-- A single bound for every index in either list, regardless of the
lengths and multiplicities. The two lists need not be sorted. -/
theorem uniform_bound :
    ∃ C : ℕ, ∀ xs ys : List ℕ, xs ≠ [] → ys ≠ [] →
      (∀ y ∈ ys, 2 ≤ y) → (∀ x ∈ xs, ∀ y ∈ ys, y + 2 ≤ x) →
      (xs.map Nat.factorial).prod = (ys.map Nat.factorial).prod →
      ∀ t ∈ xs ++ ys, t < C := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp Power373.eventually_big
  refine ⟨2*N, ?_⟩
  intro xs ys hx hy low gap eq t ht
  have hmax : ys.max hy + 2 < N := by
    by_contra! h
    exact Separated.exclude_of_pair Hickerson.pair (hN _ h) hx
      (fun x hmem => gap x hmem _ (List.max_mem hy))
      (fun y hmem => ⟨low y hmem, Nat.add_le_add_right (List.le_max_of_mem hmem) 2⟩) eq
  rcases List.mem_append.mp ht with hleft | hright
  · have hlt := transfer hy low gap eq t hleft
    omega
  · have hle : t ≤ ys.max hy := List.le_max_of_mem hright
    omega

end Separated
