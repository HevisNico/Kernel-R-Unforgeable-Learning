module

public import ExposureBudget

/-! Small-face theorems with explicit base-two error terms for the two
orders of observation. A squared inequality avoids rounding the precision. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

variable {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y] [Nonempty Y]
  {k e d : ℕ} {a δ : ℝ} {f : Bits I → Y}

theorem small_transcript (hl : TableLaw f (k+e) δ) (hi : Fintype.card I = k+e+d)
    (hk : 2 ≤ k) (hn : Fintype.card I ≤ 2^(2*(k+e)+2))
    (ha : 0 ≤ a) (ha' : a ≤ 2)
    (hp : 3*(Fintype.card Y:ℝ) + 4*(k+2:ℝ)^3 ≤ 2^k*a^2) :
    Transcript (d+e) f (a + 1/2^(k+e) + (Fintype.card I).choose (k+e)*δ) := by
  intro b hb
  have hm := transcript hl hi (show 0 ≤ a/2 by positivity) (by linarith) ha b hb
  have ht := small_risk (q := 1) (z := Fintype.card Y) (ν := 1) (t := a/2) (a := a)
    hk hn (Nat.two_pow_pos _) (by linarith)
  rw [Nat.cast_one,one_mul] at ht
  unfold cost at hm
  linarith only [hm,ht]

theorem small_candidate (hl : TableLaw f (k+e) δ) (hi : Fintype.card I = k+e+d)
    (hk : 2 ≤ k) (hn : Fintype.card I ≤ 2^(2*(k+e)+2))
    (hq : Fintype.card Y ≤ 2^(k+e)) (ha : 0 ≤ a) (ha' : a ≤ 2)
    (hp : (Fintype.card Y:ℝ) * (3 + 4*(k+2:ℝ)^3) ≤ 2^k*a^2) :
    Secure (d+e) f (a + 1/2^(k+e) + (Fintype.card Y:ℝ)*(Fintype.card I).choose (k+e)*δ) := by
  let Q := (Fintype.card Y:ℝ)
  have hQ : 0 < Q := by unfold Q; positivity
  intro b hb
  have hm := candidate_first hl hi (show 0 ≤ a/2 by positivity) (by linarith)
    (show 0 ≤ a/Q by positivity) b hb
  have he : 3/4*(1:ℝ)+(k+2:ℝ)^3 ≤ 2^k*(a/2*(a/Q)-Q⁻¹*(a/2)^2) := by
    change Q * _ ≤ _ at hp
    field_simp
    linarith
  have ht := small_risk hk hn hq (z := 1) (ν := Q⁻¹) (t := a/2) (a := a/Q)
    (by rwa [Nat.cast_one])
  rw [pow_one] at ht
  unfold cost at hm
  have eq : Q * (a/Q) = a := by field_simp
  unfold Q at *
  linarith only [hm,ht,eq]

theorem polynomial_bounds {k K n r : ℕ} (hn : 0 < n) (hK : K = Nat.log 2 n/2)
    (hK' : 10 ≤ K) (hk : 2 ≤ k) (hk' : k ≤ K) (hr : r ≤ k) :
    ∃ f : Word n → Word r, TableLaw f K 0 ∧
      (∀ a : ℝ, 0 ≤ a → a ≤ 2 → 3*2^r + 4*(k+2:ℝ)^3 ≤ 2^k*a^2 →
        Transcript (n-k) f (a+1/2^K)) ∧
      (∀ a : ℝ, 0 ≤ a → a ≤ 2 → 2^r*(3 + 4*(k+2:ℝ)^3) ≤ 2^k*a^2 →
        Secure (n-k) f (a+1/2^K)) := by
  have hkn : K ≤ n := by have := Nat.log_le_self 2 n; omega
  obtain ⟨f,hl⟩ := logarithmic_faces hn (by omega) (by omega : r ≤ Nat.log 2 n / 2)
  rw [← hK] at hl
  refine ⟨f,hl,?_⟩
  let e := K-k
  let d := n-K
  have h₁ : k+e = K := by unfold e; omega
  have h₂ : d+e = n-k := by unfold e d; omega
  have hi : Fintype.card (Fin n) = k+e+d := by rw [Fintype.card_fin]; unfold d; omega
  have hb : Fintype.card (Fin n) ≤ 2^(2*(k+e)+2) := by
    rw [Fintype.card_fin]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hc : Fintype.card (Word r) = 2^r := by simp [Word,Bits]
  rw [← h₁] at hl
  constructor
  · intro a ha ha' hp
    simpa only [h₁,h₂,mul_zero,add_zero] using small_transcript hl hi hk hb ha ha'
      (by rwa [hc,Nat.cast_pow,Nat.cast_ofNat])
  intro a ha ha' hp
  have hq : Fintype.card (Word r) ≤ 2^(k+e) := by
    rw [hc]; exact Nat.pow_le_pow_right (by decide) (by omega)
  simpa only [h₁,h₂,mul_zero,add_zero] using small_candidate hl hi hk hb hq ha ha'
    (by rwa [hc,Nat.cast_pow,Nat.cast_ofNat])

end Exposure
