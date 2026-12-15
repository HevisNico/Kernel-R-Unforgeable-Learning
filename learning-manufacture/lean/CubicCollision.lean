module

public import QuarticRank
public import KernelTail

/-! Collision probability for two independent draws and the exceptional pairs for fixed first panels. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Obstruction
open Quartic
open scoped BigOperators Classical

variable {X Y : Type} [Fintype X] [Fintype Y]

def mark (P : Prop) : ℝ := if P then 1 else 0

theorem collision [Nonempty X] [Nonempty Y] (f : X → Y) :
    1 / (Fintype.card Y : ℝ) ≤ 𝔼 p : X × X, mark (f p.1 = f p.2) := by
  let g (a : Y) (x : X) := mark (f x = a)
  have mass : ∑ a, 𝔼 x, g a x = 1 := by
    rw [← Finset.expect_sum_comm]
    simp [g,mark]
  have iden (x y : X) : mark (f x = f y) = ∑ a, g a x * g a y := by
    rw [Finset.sum_eq_single (f x)]
    · by_cases h : f x = f y <;> simp [g,mark,h,eq_comm]
    · intro a _ h
      simp [g,mark,Ne.symm h]
    simp
  rw [← Finset.univ_product_univ,Finset.expect_product]
  simp_rw [iden,Finset.expect_sum_comm,← Finset.mul_expect,← Finset.expect_mul]
  have t := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => 𝔼 x, g a x) (fun _ => 1)
  simp only [mul_one,mass,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at t
  rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := Y))]
  simpa only [sq,mul_one] using t

variable {I : Type} [Fintype I] [DecidableEq I] {b : ℕ}

theorem exceptional_pair (i k : Panel I b) (ne : i ≠ k) :
    prob (fun u : Panel I b × Panel I b => exceptional (i,k,u.1,u.2)) ≤
      2 / (Fintype.card (Panel I b) : ℝ) := by
  let encode : {u : Panel I b × Panel I b // exceptional (i,k,u.1,u.2)} →
      Bool × Panel I b := fun ⟨(r,s),_⟩ => (decide (r = s),r)
  have inj : Function.Injective encode := by
    rintro ⟨⟨r,s⟩,h⟩ ⟨⟨v,w⟩,g⟩ e
    simp only [exceptional,ne,false_or] at h g
    simp only [encode,Prod.mk.injEq] at e
    obtain ⟨e,rfl⟩ := e
    apply Subtype.ext
    by_cases a : r = s
    · simp_all
    have d : r ≠ w := by simpa [a] using e
    have eq := (h.resolve_left a).symm.trans (g.resolve_left d)
    simp_all
  have t := Fintype.card_le_of_injective encode inj
  rw [Fintype.card_prod,Fintype.card_bool] at t
  let _ : Nonempty (Panel I b) := ⟨i⟩
  rw [prob,Fintype.card_prod]
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr t) (by positivity)).trans_eq ?_
  push_cast
  field_simp

end ProbeBounds.Obstruction
