module

public import ArithLayerAssembly
public import ArithTraceSupport

/-! Encoding the list of vertices costs at most S bits per block.
Repeated encodings leave existential acceptance unchanged. The resulting
bounds apply directly to layered programs, including repeated tests. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
namespace Layered
open ProbeBounds
variable {I Q E : Type} [Fintype I] [DecidableEq I] [Fintype Q] [Field E]
    [Algebra F E] [Fintype E] {S T l : ℕ} (D : Layered I Q T)

theorem recognizes {f : (I → F) → ℝ} (hw : Fintype.card Q ≤ 2^S) (h : D.bounded l)
    (hf : ∀ x, f x = 1 ↔ D.accepts x) : Recognizes f S T l := by
  intro r B hr _ ht
  have hc : Fintype.card (Fin r → Q) ≤ Fintype.card (Fin (2^(S*r))) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,pow_mul]
    exact Nat.pow_le_pow_left hw _
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hc
  have : Nonempty (Fin r → Q) := ⟨fun _ => D.start⟩
  refine ⟨fun i => D.records h B (Function.invFun ι i),?_⟩
  intro x
  rw [hf,D.assemble h B hr ht]
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨ι g,by simpa only [Function.leftInverse_invFun ι.injective g] using hg⟩
  rintro ⟨i,hi⟩
  exact ⟨_,hi⟩

theorem power_lower (B : (I → F) ≃ₗ[F] E) {χ : Mask E} (hχ : χ ≠ 0)
    (hw : Fintype.card Q ≤ 2^S) (h : D.bounded l)
    (hf : ∀ x, sign (χ ((B x)^31)) = 1 ↔ D.accepts x)
    (hk : 129 ≤ multiplier (Fintype.card I) (S+1+4*l)) :
    Fintype.card I * Nat.log 2 (Fintype.card I/(S+1+4*l)) < 140*T :=
  power_support B hχ (D.recognizes hw h hf) hk

theorem inverse_lower (B : (I → F) ≃ₗ[F] E) {χ : Mask E} (hχ : χ ≠ 0)
    (hw : Fintype.card Q ≤ 2^S) (h : D.bounded l)
    (hf : ∀ x, sign (χ (B x)⁻¹) = 1 ↔ D.accepts x)
    (hk : 129 ≤ multiplier (Fintype.card I) (S+1+4*l)) :
    Fintype.card I * Nat.log 2 (Fintype.card I/(S+1+4*l)) < 140*T :=
  BinarySum.inverse_support B hχ (D.recognizes hw h hf) hk

end Layered

end Arithmetic
