module

public import CubePermutation

/-! All other rows are constants or one-letter functions. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.Triple.Mixed
open Words Function
open scoped Classical BigOperators

variable {n m R d : ℕ} {H : Host n m} {j k : Fin m}
  {X I : Type} {v : I → X → Bool} (P : Pattern H)

theorem shape {a} (e : Edge H j R k a) (z : Seed n) :
    eval P z k = order (P.bin k) a (z (H k a)) (z (kids (H k) a 0)) (z (kids (H k) a 1)) := by
  by_cases b : P.bin k
  · have g := active P e b
    fin_cases a <;> first | contradiction | simp only [eval,offset,order,ite_eq_left b]; rfl
  simp only [eval,offset,order,ite_eq_right b,← mul_assoc]
  exact Triple.shape H k a z

theorem visible (clean : Clean H j R) (w : Word v) (hw : w.length ≤ 2^(R/2))
    (s : Seed n) (ne : k ≠ j) :
    Single v (fun x => eval P (actual P w x s clean) k) := by
  by_cases h : ∃ a, Edge H j R k a
  · obtain ⟨a,e⟩ := h
    simp only [shape P e,inside,at_child P w s clean e]
    exact single _ _ _ _ _
  have f (i) : R < Distance H j R (H k i) := lt_of_not_ge (fun g => h (orient ne g))
  exact .inl ⟨eval P s k,by
    intro x
    simp only [eval,offset,inside,boundary P w s clean hw (f 0),
      boundary P w s clean hw (f 1),boundary P w s clean hw (f 2),Packet.fixed_value]⟩

theorem conditional_gap (clean : Clean H j R)
    (hd : 2 ≤ d) (room : 59 * 4^TriSum.needed d ≤ 2^(R/2))
    (T : Seed m → Bool) (ht : Poly coord d T) (a b : A) :
    |conditional P j a (T ∘ put j a) - conditional P j b (T ∘ put j a)| ≤ (1/2:ℝ)^d := by
  obtain ⟨w,_,hw,runw⟩ := selector (TriSum.logarithmic_depth d (by omega)) b a
  let V := fun s x => put j a (eval P (actual P w x s clean))
  let p := fun t : Bool => conditional P j (if t then a else b) (T ∘ put j a)
  have sample : ∀ x, (𝔼 s, bit (T (V s x))) = p (TriSum.hard d x) := by
    intro x
    unfold p conditional
    rw [← runw x]
    exact Fintype.expect_equiv (perm P w x clean) _ _ (fun _ => rfl)
  have lit : ∀ s, (fun _ : Seed n => false) s = false →
      ∀ i, Poly (TriSum.read d) 1 (fun x => coord i (V s x)) := by
    intro s _ i
    by_cases h : i.1 = j
    · simp only [coord,V,put,h,update_self]
      exact .weaken (by decide : 0 ≤ 1) (.const _)
    simp only [coord,V,put,update_of_ne h]
    exact indicator _ (visible P clean w (hw.trans room) s h) _
  have z := projected_gap (TriSum.hard d) (xorMaj_balanced _ _) V T p sample
    (fun _ => false) (by positivity) coord (TriSum.read d) ht lit
    (TriSum.correlation_proved d hd)
  simpa [p,bit] using z

theorem bound (clean : ∀ j, Clean H j R) (hd : 2 ≤ d)
    (room : 59 * 4^TriSum.needed d ≤ 2^(R/2)) (T : Seed m → Bool) (ht : Poly coord d T) :
    |law (eval P) T - uniform T| ≤ m*(1/2:ℝ)^d := by
  have empty : Peelable (eval P) ∅ := by
    intro C sub ne
    exact (ne.mono sub).ne_empty rfl |>.elim
  refine (generator_bound _ _ empty Finset.univ.toList (by simp) coord d
    (fun _ => (1/2:ℝ)^d) (fun k _ => closed k) (conditional P)
    (fun k _ => split_law P k) (fun k _ => conditional_gap P (clean k) hd room) T ht).trans ?_
  simp [List.map_const',List.sum_replicate]

end GrowingDegree.Triple.Mixed
