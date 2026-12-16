module

public import SixFifthsDefs
public import MiddleBitSampling

/-! The target condition (2) is symmetric under exchanging the two words, so
the tests of Proposition `pr:tests` "may be applied in either orientation":
a target condition for the unread sets `(v,u)` of `(y,x)` gives one for `(u,v)`.
The specification is exchanged digit for digit and the product commutes. -/
@[expose] public section
noncomputable section
namespace SixFifths.ETest
open Finset MiddleBit SixFifths
open scoped BigOperators Classical

variable {n : ℕ}

/-- Exchange the word of a flip. -/
def swapFlip (f : Option (Bool × ℕ)) : Option (Bool × ℕ) := f.map fun bi => (!bi.1, bi.2)

/-- Exchange the two words of a specification. -/
def swapSpec (s : Spec) : Spec := ⟨swapFlip s.flip, s.pinY, s.pinX, s.valY, s.valX⟩

theorem applyFlip_swap (f : Option (Bool × ℕ)) (z : Pair) :
    applyFlip (swapFlip f) z.swap = (applyFlip f z).swap := by
  rcases f with _ | ⟨b, i⟩
  · rfl
  · cases b <;> rfl

theorem admissible_swap {u v X Y : Word} {s : Spec} (hs : s.Admissible u v X Y) :
    (swapSpec s).Admissible v u Y X := by
  have hp := hs.pins
  refine ⟨fun i h => ?_, fun i h => ?_, hs.pinY, hs.pinX, (by simp only [swapSpec]; omega),
    hs.valY, hs.valX⟩
  · rcases hf : s.flip with _ | ⟨b, j⟩
    · simp [swapSpec, swapFlip, hf] at h
    · simp only [swapSpec, swapFlip, hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hb, rfl⟩ := h
      have : b = true := by simpa using hb
      subst this
      exact hs.flipY j hf
  · rcases hf : s.flip with _ | ⟨b, j⟩
    · simp [swapSpec, swapFlip, hf] at h
    · simp only [swapSpec, swapFlip, hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hb, rfl⟩ := h
      have : b = false := by simpa using hb
      subst this
      exact hs.flipX j hf

theorem missEvent_swap {W : ℕ} {X Y : Word} (s : Spec) (t : Bool) (z : Pair) :
    MissEvent n W Y X (swapSpec s) t z.swap ↔ MissEvent n W X Y s t z := by
  have hf : applyFlip (swapSpec s).flip z.swap = (applyFlip s.flip z).swap := applyFlip_swap _ _
  have ht : ∀ a b, tested Y X (swapSpec s) z.swap b a = (tested X Y s z a b).swap := by
    intro a b
    unfold tested
    rw [hf]
    rfl
  have hp : ∀ w : Pair, MiddleBit.product n w.swap = MiddleBit.product n w := fun w => by
    simp only [MiddleBit.product, Prod.fst_swap, Prod.snd_swap, mul_comm]
  unfold MissEvent Missed
  rw [hf]
  simp only [Prod.fst_swap, Prod.snd_swap, ht, hp]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, h1, fun a ha b hb => h3 b hb a ha⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, h1, fun b hb a ha => h3 a ha b hb⟩

/-- Exchanging the two words preserves condition (2) for given free sets. -/
theorem targets_swap {W : ℕ} {u v X Y : Word} (h : Targets n W v u Y X) :
    Targets n W u v X Y := by
  obtain ⟨hF, hT⟩ := h
  refine ⟨⟨hF.subY, hF.subX, hF.zeroY, hF.oneY, hF.zeroX, hF.oneX, hF.large.symm⟩,
    fun s hs t => ?_⟩
  have := hT (swapSpec s) (admissible_swap hs) t
  rw [← swap_prob] at this
  simpa only [missEvent_swap] using this

/-- **Either orientation.** A target condition for the unread positions
`(v,u)` of `(y,x)` is one for `(u,v)`. -/
theorem targetCondition_swap {p C : ℕ} {u v : Word} (h : TargetCondition n p C v u) :
    TargetCondition n p C u v := by
  obtain ⟨Y, X, h⟩ := h
  exact ⟨X, Y, targets_swap h⟩

end SixFifths.ETest
