module

public import ArithLeaves

/-! The two-tree lemma in sixteenth-power form. The two trees may use
different binary bases. The tests used in time blocks are real indicators. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open ProbeBounds
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [AddCommGroup V]
  [Module F V] {m b : ℕ} {δ : ℝ} {f : V → ℝ}

abbrev Four := Bool × Bool

theorem two_trees (hf : Cancels Four f δ) (hd : 0 ≤ δ) (hb : b ≤ Fintype.card I)
    (B C : (I → F) ≃ₗ[F] V) (R T : Tree I F) (hr : R.misses m) (ht : T.misses m)
    (u v : ℂ → ℝ) (hu : u 0 = 0) (hv : v 0 = 0)
    (ur : ∀ x, |u (R.run x)| ≤ 1) (vt : ∀ x, |v (T.run x)| ≤ 1) :
    (ratio (Fintype.card I) m b ^ 4 *
       (𝔼 x, f x * (u (R.run (B.symm x)) * v (T.run (C.symm x)))))^16 ≤
      δ + 15/((Fintype.card I).choose b:ℝ) := by
  have hc : Fintype.card (Panel I b) = (Fintype.card I).choose b := by
    simp only [Panel,Fintype.card_coe,card_powersetCard,card_univ]
  have : Nonempty (Panel I b) :=
    Fintype.card_pos_iff.mp (hc.symm ▸ Nat.choose_pos hb)
  let D := fun c : Bool =>
    if c then tree_pair B b R hr u hu ur else tree_pair C b T ht v hv vt
  have hh := simultaneous_bound D hf hd
  rw [hc,Fintype.card_bool,← pow_mul] at hh
  norm_num [D,tree_pair] at hh
  exact hh

def Tests (m : ℕ) (f : (I → F) → ℝ) (ε : ℝ) : Prop :=
  ∀ R T : Tree I F, R.bounded → R.misses m → T.bounded → T.misses m →
    |𝔼 x, f x * ((R.run x).re * (T.run x).re)| ≤ ε

theorem two_tests {g : (I → F) → ℝ} (hf : Cancels Four g δ) (hd : 0 ≤ δ)
    (hb : b ≤ m) (hm : m ≤ Fintype.card I) {ε : ℝ} (he : 0 ≤ ε)
    (hc : δ + 15/((Fintype.card I).choose b:ℝ) ≤
      (ratio (Fintype.card I) m b ^ 4 * ε)^16) : Tests m g ε := by
  intro R T hR hr hT ht
  have hp : 0 < ratio (Fintype.card I) m b :=
    div_pos (by exact_mod_cast Nat.choose_pos hb)
      (by exact_mod_cast Nat.choose_pos (hb.trans hm))
  have hs := two_trees hf hd (hb.trans hm) (LinearEquiv.refl F _) (LinearEquiv.refl F _)
    R T hr ht Complex.re Complex.re rfl rfl
    (fun x => (Complex.abs_re_le_norm _).trans (hR x))
    (fun x => (Complex.abs_re_le_norm _).trans (hT x))
  apply le_of_mul_le_mul_left _ (pow_pos hp 4)
  apply le_of_pow_le_pow_left₀ (by decide : (16:ℕ) ≠ 0) (by positivity)
  rw [mul_pow,show (16:ℕ) = 2*8 from rfl,(even_two_mul _).pow_abs,← mul_pow]
  exact hs.trans hc

end Arithmetic
