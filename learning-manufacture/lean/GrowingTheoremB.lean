module

public import TripleIndex
public import RandomTriple

/-! Theorem B. Uniform simple labelled matchings and one deterministic
program for the entire family. Both estimates quantify over all pins. -/
@[expose] public section
namespace GrowingDegree
open Filter Triple Triple.Access
open TriSum (degree eta flag)
open scoped BigOperators Topology

namespace Triple.Access

structure Program where
  diff : Expr
  yes : Expr
  no : Expr

def Program.eval (p : Program) (x : Input) :=
  if p.diff.eval x < 0 then p.yes.eval x else p.no.eval x

def Program.cost (p : Program) (x : Input) :=
  p.diff.cost x + p.yes.cost x + p.no.cost x + 1

theorem direct_access : ∃ p : Program, ∃ d : ℕ, ∀ x : Input,
    p.eval x = (Family.host x.q x.row x.slot).val ∧ p.cost x ≤ d*(budget x.q)^3 := by
  obtain ⟨cmp,hcmp⟩ := posCode.int.sub cutCode.int
  have l : NatCode left :=
    (componentCode (.inl rfl) (by decide) posCode).add (lengthCode.mul slotCode)
  have r : NatCode right :=
    (cutCode.add (componentCode (.inr rfl) (by decide) shiftCode)).add (lengthCode.mul slotCode)
  obtain ⟨a,ha⟩ := l
  obtain ⟨b,hb⟩ := r
  obtain ⟨_,u,hu⟩ := cmp.bound
  obtain ⟨_,v,hv⟩ := a.bound
  obtain ⟨_,w,hw⟩ := b.bound
  refine ⟨⟨cmp,a,b⟩,u+v+w+1,fun x => ⟨?_,?_⟩⟩
  · have eq := congrArg (fun t : ℕ => (t:ℤ)) (select x)
    simpa [Program.eval,hcmp,ha,hb,sub_neg,apply_ite] using eq
  · simp only [Program.cost,Nat.add_mul,one_mul]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hu x).2 (hv x).2) (hw x).2)
      (by exact Nat.succ_le_of_lt (by unfold budget; positivity))

def listing (p : Program) (q : ℕ) :=
  ∑ j : Fin (4*q), ∑ a : Fin 3, p.cost ⟨q,j,a⟩

theorem list_bound {p : Program} {d : ℕ} (h : ∀ x, p.cost x ≤ d*(budget x.q)^3) (q : ℕ) :
    listing p q ≤ 12*d*q*(2*q+8)^6 := by
  have g : (budget q)^3 ≤ (2*q+8)^6 := by
    rw [budget,← pow_mul]
    exact Nat.pow_le_pow_left (by have := Nat.log_le_self 2 q; omega) _
  refine le_trans (b := ∑ _j : Fin (4*q), ∑ _a : Fin 3, d*(2*q+8)^6)
    (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ =>
      (h ⟨q,j,a⟩).trans (Nat.mul_le_mul_left d g)) ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  exact le_of_eq (by ring)

end Triple.Access

theorem theorem_B :
    ∃ η γ : ℝ, 0 < η ∧ 0 < γ ∧
      (∀ᶠ q : ℕ in atTop, Nonempty (Config (3*q) (4*q))) ∧
      Tendsto (fun q : ℕ => 𝔼 c : Config (3*q) (4*q),
        flag (¬ Fools c.H (degree η (3*q)) (Real.exp (-((↑(3*q) : ℝ)^γ))))) atTop (𝓝 0) ∧
      (∀ᶠ q : ℕ in atTop, Simple (Family.host q) ∧ Regular (Family.host q) ∧
        Fools (Family.host q) (degree η (3*q)) (Real.exp (-((↑(3*q) : ℝ)^γ)))) ∧
      ∃ p : Program, ∃ d : ℕ,
        (∀ x : Triple.Access.Input, p.eval x = (Family.host x.q x.row x.slot).val ∧
          p.cost x ≤ d*(budget x.q)^3) ∧
        ∀ q, listing p q ≤ 12*d*q*(2*q+8)^6 := by
  obtain ⟨p,d,h⟩ := direct_access
  exact ⟨eta,eta/2,by unfold eta; norm_num,by unfold eta; norm_num,
    support,random_B,explicit_B.mono fun _ g => ⟨g.1,g.2.1,g.2.2.2⟩,
    p,d,h,list_bound (fun x => (h x).2)⟩

end GrowingDegree
