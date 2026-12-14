module

public import ProductFibre

/-! The balanced input in §2 and the approximation transfer of §8. -/
@[expose] public section
noncomputable section
namespace GrowingDegree
open scoped BigOperators

abbrev Block (l : ℕ) := Fin (2*l+1) → Bool

def majority {l : ℕ} (x : Block l) : Bool :=
  decide (l < (Finset.univ.filter fun i => x i = true).card)

theorem majority_flip {l : ℕ} (x : Block l) :
    majority (l := l) (fun i => !(x i)) = !(majority x) := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => x i = true)
  rw [Finset.card_univ, Fintype.card_fin] at h
  apply Bool.eq_iff_iff.mpr
  simp [majority] at *
  omega

/-- One distinguished block, followed by k further disjoint blocks. -/
abbrev Input (k l : ℕ) := Block l × (Fin k → Block l)

def xorMaj (k l : ℕ) (x : Input k l) : Bool :=
  majority x.1 ^^ (List.ofFn fun i => majority (x.2 i)).foldr Bool.xor false

theorem xorMaj_balanced (k l : ℕ) : Balanced (xorMaj k l) := by
  let e : Input k l ≃ Input k l :=
    Function.Involutive.toPerm (fun x => (fun i => !(x.1 i),x.2)) (by
      intro x
      simp)
  apply balanced_of_flip _ e
  intro x
  change xorMaj k l (fun i => !(x.1 i),x.2) = !(xorMaj k l x)
  simp [xorMaj,majority_flip]

variable {X Y S : Type*} [Fintype X] [Nonempty X] [Fintype S] [Nonempty S]

def accept (F : X → Y) (C : Y → Bool) := 𝔼 x, bit (C (F x))

theorem approximation_error (F : X → Y) (C : Y → Bool) (P : S → Y → Bool)
    {ε : ℝ} (err : ∀ y, (𝔼 s, |bit (C y) - bit (P s y)|) ≤ ε) :
    |accept F C - 𝔼 s, accept F (P s)| ≤ ε := by
  unfold accept
  rw [Finset.expect_comm (f := fun s x => bit (P s (F x))), ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty ?_)
  intro x _
  rw [← Fintype.expect_const (ι := S) (bit (C (F x))), ← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (err _)

theorem circuit_transfer {Z : Type*} [Fintype Z] [Nonempty Z]
    (F : X → Y) (U : Z → Y) (C : Y → Bool) (P : S → Y → Bool)
    {ε δ : ℝ} (err : ∀ y, (𝔼 s, |bit (C y) - bit (P s y)|) ≤ ε)
    (bound : ∀ s, |accept F (P s) - accept U (P s)| ≤ δ) :
    |accept F C - accept U C| ≤ δ + 2*ε := by
  have h : |(𝔼 s, accept F (P s)) - 𝔼 s, accept U (P s)| ≤ δ := by
    rw [← Finset.expect_sub_distrib]
    exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun s _ => bound s)
  have f := approximation_error F C P err
  have u := approximation_error U C P err
  rw [abs_le] at f u h ⊢
  constructor <;> linarith

end GrowingDegree
