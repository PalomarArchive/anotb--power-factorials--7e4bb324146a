module

public import Hickerson.LargeVerify

@[expose] public section

namespace Hickerson.Large

/-- The two-prime boost is used on the narrowest m intervals. -/
inductive Mode where
  | plain (one : Cert)
  | split (h x y z : ℕ) (low even both : Cert)

structure Row where
  b : ℕ
  B : ℕ
  mode : Mode

def Mode.check (a b hi B : ℕ) : Mode → Bool
  | .plain one => one.check a hi B 0 0
  | .split h x y z low even both =>
      decide (hi = 2) && decide (b ≤ 300) &&
      decide (b.factorial * 2^(7*x) < 2^(2*h+6)) &&
      decide (b.factorial * 2^(y+12*z) < 2^(2*h+11)) &&
      low.check a hi h 0 0 && even.check a hi B y 0 && both.check a hi B x z

theorem Mode.sound {n d m a b hi B : ℕ} {l : List ℕ} {v : Mode}
    (hc : Case n d m l) (hd : d ≤ hi) (ha : a ≤ m) (hb : m ≤ b)
    (hn : n < 2^B) (ht : Mode.check a b hi B v = true) : False := by
  cases v with
  | plain one => exact Cert.sound hc hd hn (plainBoost hc ha) ht
  | split h x y z low even both =>
    simp only [Mode.check, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨⟨⟨⟨⟨he, hB⟩, h2⟩, h3⟩, hlo⟩, hev⟩, hbo⟩ := ht
    rcases lt_or_ge n (2^h) with hh|hh
    · exact Cert.sound hc hd hh (plainBoost hc ha) hlo
    have hd2 : d = 2 := le_antisymm (by omega) hc.hd
    subst d
    rcases hc.boost ha hb hB hh h2 h3 with hu | hu
    · exact Cert.sound hc hd hn hu hev
    · exact Cert.sound hc hd hn hu hbo

def cover (lo hi : ℕ) : ℕ → List Row → Bool
  | a, [] => decide (4096 ≤ a)
  | a, r :: rs =>
      decide (a ≤ r.b) && decide (r.b ≤ 4095) && checkBudget a r.b lo hi r.B &&
      Mode.check a r.b hi r.B r.mode && cover lo hi (r.b + 1) rs

theorem cover_sound {n d m lo hi : ℕ} {l : List ℕ}
    (hc : Case n d m l) (hadm : Admissible n d m) (hcut : m < 4096)
    (hlo : lo ≤ d) (hhi : d ≤ hi) (hmax : hi ≤ 4096)
    (a : ℕ) (ha : 128 ≤ a) (ham : a ≤ m) (rows : List Row)
    (ht : cover lo hi a rows = true) : False := by
  induction rows generalizing a with
  | nil =>
    simp only [cover, decide_eq_true_eq] at ht
    omega
  | cons r rs ih =>
    simp only [cover, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨⟨⟨hab, hend⟩, hb⟩, hmode⟩, htail⟩ := ht
    rcases le_or_gt m r.b with h | h
    · have hn := checkBudget_sound hadm hlo hhi ha ham h (by omega) hmax hb
      exact Mode.sound hc hhi ham h hn hmode
    · exact ih (r.b + 1) (by omega) h htail

end Hickerson.Large
