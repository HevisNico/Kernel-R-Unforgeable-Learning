module

public import CubeWord
public import CubeGlue

/-! No assumption on which product values are cubes is needed. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.Cube
open Words Chains
open scoped BigOperators

variable {l d : ℕ}

def original (g : A) (x : Input l) := pack l (output l g x)

theorem translated (i : Option (Fin l)) (r b : A) :
    Poly (indicators l) 1 (fun w => decide
      ((match i with | none => w.2 | some j => w.1 j) * r = b)) := by
  have eq (z : A) : z*r = b ↔ z = b*r⁻¹ := by
    constructor
    · intro h; rw [← h]; simp
    intro h; rw [h]; simp
  simp only [eq]
  cases i with
  | none => exact .coord (none,b*r⁻¹)
  | some j => exact .coord (some j,b*r⁻¹)

theorem reads (s : Fin l → Side) (i : Core l × A) :
    Poly (indicators l) 1 (fun w => hot i (pack l (unfoldWord l (s,w)))) := by
  rcases i with ⟨_|⟨j,a⟩,b⟩
  · exact translated none (suffix l s)⁻¹ b
  fin_cases a
  · exact translated (some j) (s j).1 b
  · exact .weaken (by decide : 0 ≤ 1) (.const (decide ((s j).1 = b)))
  · exact .weaken (by decide : 0 ≤ 1) (.const (decide ((s j).2.1 = b)))
  exact .weaken (by decide : 0 ≤ 1) (.const (decide ((s j).2.2 = b)))

theorem core_gap (g : A) (hd : 2 ≤ d) (room : 59 * 4^TriSum.needed d ≤ l) :
    Gap (original (l := l) g) d ((1/2:ℝ)^d) := by
  intro T ht
  let V (s : Fin l → Side) (w : Tuple l) := T (pack l (unfoldWord l (s,w)))
  have each (s : Fin l → Side) :
      |uniformFibre l (g^3) (V s) - 𝔼 w, bit (V s w)| ≤ (1/2:ℝ)^d :=
    fibre_uniform (TriSum.logarithmic_depth d (by omega)) (xorMaj_balanced _ _) room _
      (V s) (ht.substitute _ (reads s)) (by positivity) (TriSum.correlation_proved d hd)
  have a : (𝔼 x : Input l, bit (T (original g x))) =
      𝔼 s, uniformFibre l (g^3) (V s) := by
    simp_rw [original,sampling]
    rw [forget (sample l g) (fun p => bit (V p.1 (close l (g^3) p.2))),pair]
    rfl
  have b : uniform T = 𝔼 s, 𝔼 w, bit (V s w) := by
    rw [uniform,← avg (pack l) (fun t => bit (T t)),
      ← avg (unfoldWord l) (fun t => bit (T (pack l t))),pair]
  rw [a,b]
  exact mean each

end GrowingDegree.Cube
