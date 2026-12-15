module

public import ArithSimultaneous
public import ProbeShort

/-! Paired containment tests on the same accepting leaf, including
repeated probes, inconsistent branches and zero leaves. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open ProbeBounds
variable {I : Type} [Fintype I] [DecidableEq I] {m b : ℕ}

def incidence (D : Panel I b) (i : I) : F := if i ∈ D.val then 1 else 0

theorem incidence_injective : Function.Injective (incidence (I := I) (b := b)) := by
  intro D E he
  apply Subtype.ext
  ext i
  have hh := congrFun he i
  by_cases hd : i ∈ D.val <;> by_cases he : i ∈ E.val <;>
    simp_all only [incidence,ite_true,ite_false,one_ne_zero,zero_ne_one]

def leaf (m : ℕ) (T : Tree I F) (w : ℂ → ℝ) (c : Bool) (x : I → F) (D : Panel I b) :=
  if avoids (trim m (T.unread x)) D then (if c then w (T.run x) else 1) else 0

def ratio (n m b : ℕ) := (m.choose b:ℝ) / n.choose b

theorem leaf_mean {T : Tree I F} (h : T.misses m) (w : ℂ → ℝ) (hw : w 0 = 0)
    (x : I → F) : (∏ c, 𝔼 D : Panel I b, leaf m T w c x D) =
      ratio (Fintype.card I) m b ^ 2 * w (T.run x) := by
  simp only [leaf,real_gate,avoid_prob]
  by_cases hn : T.run x = 0
  · simp [hn,hw]
  rw [trim_card (h _ hn)]
  simp [ratio,sq,mul_assoc,mul_comm]

theorem leaf_stable (T : Tree I F) (w : ℂ → ℝ) (z : Bool → Panel I b) (x y : I → F)
    (he : ∀ i, (∀ c, i ∉ (z c).val) → y i = x i) :
    (∏ c, leaf m T w c y (z c)) = ∏ c, leaf m T w c x (z c) := by
  have hs (u v : I → F) (hu : ∀ c, avoids (trim m (T.unread u)) (z c))
      (hv : ∀ i, (∀ c, i ∉ (z c).val) → v i = u i) :
      T.run v = T.run u ∧ T.unread v = T.unread u :=
    T.stable fun i hi => hv i fun c hc => hi (trim_sub m _ (hu c hc))
  by_cases hx : ∀ c, avoids (trim m (T.unread x)) (z c)
  · obtain ⟨e,r⟩ := hs x y hx he
    simp only [leaf,e,r]
  by_cases hy : ∀ c, avoids (trim m (T.unread y)) (z c)
  · obtain ⟨e,r⟩ := hs y x hy (fun i h => (he i h).symm)
    simp only [leaf,e,r]
  push Not at hx hy
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  exact (prod_eq_zero (mem_univ j) (by simp [leaf,hj])).trans
    (prod_eq_zero (mem_univ i) (by simp [leaf,hi])).symm

variable {V : Type} [AddCommGroup V] [Module F V]

def tree_pair (B : (I → F) ≃ₗ[F] V) (b : ℕ) (T : Tree I F) (h : T.misses m)
    (w : ℂ → ℝ) (hw : w 0 = 0) (hu : ∀ x, |w (T.run x)| ≤ 1) :
    Pairing V (Panel I b) (ratio (Fintype.card I) m b) where
  u D := B (incidence D)
  inj := B.injective.comp incidence_injective
  value x := w (T.run (B.symm x))
  test c x D := leaf m T w c (B.symm x) D
  unit c x D := by
    unfold leaf
    split
    · split
      · exact hu _
      simp
    simp
  mean x := leaf_mean h w hw _
  stable x z := by
    apply leaf_stable
    intro i hi
    simp [Pi.add_apply,incidence,hi]

end Arithmetic
