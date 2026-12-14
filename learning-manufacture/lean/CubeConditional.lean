module

public import CubePlan

/-! Conditional product law with one or two free suffix factors. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.Triple.Mixed
open Words Function
open scoped Classical BigOperators

variable {n m : ℕ} {H : Host n m} {k : Fin m} {R : ℕ} {a : Fin 3} {u : Fin n}
  {X I : Type} {v : I → X → Bool} (P : Pattern H)

def offset (j : Fin m) (x : Seed n) :=
  if P.bin j then x (H j 1) else x (H j 1) * x (H j 2)

def eval (x : Seed n) (j : Fin m) := x (H j 0) * offset P j x

def force (j : Fin m) (x : Seed n) (a : A) :=
  update x (H j 0) (a * (offset P j x)⁻¹)

variable (j : Fin m)
theorem offset_force (x : Seed n) (a : A) :
    offset P j (force P j x a) = offset P j x := by
  have ne (k : Fin 3) (hk : k ≠ 0) : H j k ≠ H j 0 := (H j).injective.ne hk
  simp only [offset,force, update_of_ne (ne 1 (by decide)),
    update_of_ne (ne 2 (by decide))]

theorem forced_value (x : Seed n) (a : A) :
    eval P (force P j x a) j = a := by
  rw [eval,offset_force P j]
  simp [force]

def exchange : Equiv.Perm (Seed n × A) :=
  Involutive.toPerm (fun w => (force P j w.1 w.2,eval P w.1 j)) (by
    rintro ⟨x,a⟩
    refine Prod.ext ?_ (forced_value P j x a)
    change force P j (force P j x a) (eval P x j) = x
    unfold force
    rw [eval]
    have e := offset_force P j x a
    unfold force at e
    rw [e]
    simp)

def conditional (a : A) (U : Seed m → Bool) :=
  𝔼 x, bit (U (eval P (force P j x a)))

theorem split_law (U : Seed m → Bool) :
    law (eval P) U = 𝔼 b, conditional P j b (fun y => U (put j b y)) := by
  have eq := Fintype.expect_equiv (exchange P j)
    (fun w => bit (U (put j w.2 (eval P (force P j w.1 w.2)))))
    (fun w => bit (U (eval P w.1))) (by
      rintro ⟨x,b⟩
      change bit (U (update _ j b)) = bit (U (eval P (force P j x b)))
      have e := forced_value P j x b
      have he : update (eval P (force P j x b)) j b = eval P (force P j x b) := by
        exact (congrArg (update (eval P (force P j x b)) j) e.symm).trans (update_eq_self _ _)
      rw [he])
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_product] at eq
  unfold conditional law
  rw [Finset.expect_comm]
  simpa only [Fintype.expect_const] using eq.symm

end GrowingDegree.Triple.Mixed
