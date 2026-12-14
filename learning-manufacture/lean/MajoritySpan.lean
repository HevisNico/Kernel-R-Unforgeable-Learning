module

public import MajorityMultiply
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Interpolation on an agreement set. The characteristic-two identity
makes it possible to remove one majority tag by subtraction. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.Window
open Function
open scoped Classical
variable {X I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  (v : I → J → X → Bool) {m d : ℕ}

def retained (m d : ℕ) (u : ↥(family I J m d)) :=
  basic v m u.val.1 u.val.2

def space (m d : ℕ) := Submodule.span K (Set.range (retained v m d))

omit [Fintype J] [DecidableEq J] in
private theorem choose_low (A : Shape I J) (T : Finset I) (bad : ¬ Keep m d A T) :
    ∃ i ∈ T, Keep m d A (T.erase i) ∧ ∀ j, j ≠ i → Keep m d A (insert j (T.erase i)) := by
  unfold Keep at bad
  push Not at bad
  obtain ⟨h,hh⟩ := bad
  refine ⟨h.choose,hh,fun _ => Finset.notMem_erase _ _,?_⟩
  intro j hj _ e
  exact (Finset.mem_insert.mp e).elim (fun k => hj k.symm) (Finset.notMem_erase _ _)

variable (size : Fintype.card J = 2*m+1) (hd : 1 ≤ d)
  {P : X → Bool} (hp : Poly (inputs v) d P) (agreement : (∑ i, factor v m i) = val ∘ P)

include size hd hp agreement

theorem interpolate (A : Shape I J) (T : Finset I) (ha : Valid m A) :
    basic v m A T ∈ space v m d := by
  have kept : ∀ B U, Valid m B → Keep m d B U → basic v m B U ∈ space v m d := by
    intro B U hb hu
    apply Submodule.subset_span
    exact ⟨⟨⟨B,U⟩,Finset.mem_sigma.mpr ⟨(mem_shapes _).mpr hb,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩⟩⟩,rfl⟩
  induction e : weight m d A using Nat.strong_induction_on generalizing A T with
  | h r ih =>
    by_cases h : Keep m d A T
    · exact kept A T ha h
    obtain ⟨i,hi,he,other⟩ := choose_low A T h
    have mul : 1 * basic v m A (T.erase i) * (val ∘ P) ∈ space v m d := by
      apply times_poly v size hd hp _ _ ha
      intro B U hb st
      rw [one_mul]
      by_cases good : Keep m d B U
      · exact kept _ _ hb good
      have := st.2 he good
      exact ih _ (by omega) _ _ hb rfl
    rw [one_mul,← agreement,Finset.mul_sum,← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← tagged,Finset.insert_erase hi] at mul
    have rem : (∑ j ∈ Finset.univ.erase i, basic v m A (T.erase i) * factor v m j)
        ∈ space v m d := by
      refine Submodule.sum_mem _ fun j hj => ?_
      rw [← tagged]
      exact kept _ _ ha (other _ (Finset.mem_erase.mp hj).1)
    simpa only [add_sub_cancel_right] using (space v m d).sub_mem mul rem

theorem all_poly {q : ℕ} {Q : X → Bool} (hQ : Poly (inputs v) q Q) :
    val ∘ Q ∈ space v m d := by
  let A : Shape I J := fun _ => ∅
  have a : Valid m A := by intro i; simp [A]
  have z : basic v m A ∅ = 1 := by simp [basic,A,mon]
  have res := times_poly v size hd hQ A ∅ a 1 (space v m d)
    (fun B U hb _ => by rw [one_mul]; exact interpolate v size hd hp agreement B U hb)
  simpa only [z,one_mul] using res


omit size hd hp agreement [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
private theorem delta [Fintype X] (sep : ∀ x y, (∀ i j, v i j x = v i j y) → x = y)
    (x : X) : ∃ q Q, Poly (inputs v) q Q ∧ ∀ y, Q y = true ↔ y = x := by
  have build (S : Finset X) : ∃ q Q, Poly (inputs v) q Q ∧ Q x = true ∧
      ∀ y ∈ S, Q y = true → y = x := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0,fun _ => true,.const _,rfl,by simp⟩
    | @insert a S _ ih =>
      obtain ⟨q,Q,hq,one,h⟩ := ih
      by_cases e : x = a
      · refine ⟨q,Q,hq,one,?_⟩
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | m
        · exact fun _ => e.symm
        exact h y m
      have ne := mt (sep x a) e
      push Not at ne
      obtain ⟨i,j,hij⟩ := ne
      let g := fun y => v i j y ^^ v i j a
      have hg : Poly (inputs v) 1 g := .add (.coord (i,j))
        (.weaken (by decide : 0 ≤ 1) (.const (v i j a)))
      refine ⟨q+1,_,.mul hq hg,?_,?_⟩
      · simp [one,g,hij]
      intro y hy eq
      rcases Finset.mem_insert.mp hy with rfl | m
      · simp [g] at eq
      exact h y m (Bool.and_eq_true _ _ |>.mp eq).1
  obtain ⟨q,Q,hq,one,h⟩ := build Finset.univ
  exact ⟨q,Q,hq,fun y => ⟨h y (Finset.mem_univ _),fun e => e.symm ▸ one⟩⟩

theorem agreement_card [Fintype X] (sep : ∀ x y, (∀ i j, v i j x = v i j y) → x = y) :
    Fintype.card X ≤ (family I J m d).card := by
  have top : space v m d = ⊤ := by
    apply top_unique
    intro f _
    let u := fun x y : X => if y = x then (1:K) else 0
    have hu (x : X) : u x ∈ space v m d := by
      obtain ⟨q,Q,hq,eq⟩ := delta v sep x
      have he : u x = val ∘ Q := by funext y; simp [u,val,eq]
      rw [he]
      exact all_poly v size hd hp agreement hq
    have he : f = ∑ x, f x • u x := by
      funext y
      simp [Finset.sum_apply,u]
    rw [he]
    exact Submodule.sum_mem _ (fun x _ => (space v m d).smul_mem _ (hu x))
  have b : Module.finrank K (space v m d) ≤ Fintype.card ↥(family I J m d) :=
    finrank_range_le_card (R := K) (retained v m d)
  rw [top,finrank_top, Module.finrank_pi, Fintype.card_coe] at b
  exact b

end GrowingDegree.Window
