module

public import TripleDistance
public import ProductFibre

/-! Conditioning on a ternary product row. The pivot slot is
overwritten, leaving its former group element as an unused coin. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.Triple
open Words
open scoped BigOperators
open Function

variable {m n : ℕ}
abbrev Seed (n : ℕ) := Fin n → A
abbrev Pin (n : ℕ) := Option (Fin n × A)
def applyPin (π : Pin n) (x : Seed n) : Seed n :=
  match π with
  | none => x
  | some (p,b) => update x p b

def eval (H : Host n m) (x : Seed n) (j : Fin m) :=
  x (H j 0) * x (H j 1) * x (H j 2)

def generator (H : Host n m) (π : Pin n) (x : Seed n) :=
  eval H (applyPin π x)

def free (π : Pin n) (i : Fin n) :=
  ∀ b, π ≠ some (i,b)

theorem read_free {π : Pin n} {i : Fin n} (h : free π i) (x : Seed n) :
    applyPin π x i = x i := by
  cases π with
  | none => rfl
  | some pb =>
    obtain ⟨p,b⟩ := pb
    have ne : i ≠ p := fun e => h b (by rw [e])
    exact update_of_ne ne _ _

theorem commute_pin {π : Pin n} {i : Fin n} (h : free π i) (x : Seed n) (b : A) :
    applyPin π (update x i b) = update (applyPin π x) i b := by
  cases π with
  | none => rfl
  | some pb =>
    obtain ⟨p,c⟩ := pb
    have ne : i ≠ p := fun e => h c (by rw [e])
    exact update_comm ne _ _ _

def offset (H : Host n m) (π : Pin n) (j : Fin m) (x : Seed n) :=
  let y := applyPin π x
  y (H j 1) * y (H j 2)

def force (H : Host n m) (π : Pin n) (j : Fin m) (x : Seed n) (a : A) :=
  update x (H j 0) (a * (offset H π j x)⁻¹)

variable (H : Host n m) (π : Pin n) (j : Fin m)

theorem first_mul (h : free π (H j 0)) (x : Seed n) :
    generator H π x j = (x (H j 0) * offset H π j x) := by
  simp only [generator,eval,read_free h,offset,mul_assoc]

theorem offset_force (h : free π (H j 0)) (x : Seed n) (a : A) :
    offset H π j (force H π j x a) = offset H π j x := by
  have ne (k : Fin 3) (hk : k ≠ 0) : H j k ≠ H j 0 := (H j).injective.ne hk
  simp only [offset,force,commute_pin h, update_of_ne (ne 1 (by decide)),
    update_of_ne (ne 2 (by decide))]

theorem forced_value (h : free π (H j 0)) (x : Seed n) (a : A) :
    generator H π (force H π j x a) j = a := by
  rw [first_mul _ _ _ h,offset_force _ _ _ h]
  simp [force]

def exchange (h : free π (H j 0)) : Equiv.Perm (Seed n × A) :=
  Involutive.toPerm (fun w => (force H π j w.1 w.2,generator H π w.1 j)) (by
    rintro ⟨x,a⟩
    refine Prod.ext ?_ (forced_value _ _ _ h x a)
    change force H π j (force H π j x a) (generator H π x j) = x
    unfold force
    rw [first_mul _ _ _ h]
    have e := offset_force H π j h x a
    unfold force at e
    rw [e]
    simp)

def conditional (a : A) (U : Seed m → Bool) :=
  𝔼 x, bit (U (generator H π (force H π j x a)))

theorem split_law (h : free π (H j 0)) (U : Seed m → Bool) :
    law (generator H π) U = 𝔼 b, conditional H π j b (fun y => U (put j b y)) := by
  have eq := Fintype.expect_equiv (exchange H π j h)
    (fun w => bit (U (put j w.2 (generator H π (force H π j w.1 w.2)))))
    (fun w => bit (U (generator H π w.1))) (by
      rintro ⟨x,b⟩
      change bit (U (update _ j b)) = bit (U (generator H π (force H π j x b)))
      have e := forced_value H π j h x b
      have he : update (generator H π (force H π j x b)) j b = generator H π (force H π j x b) := by
        exact (congrArg (update (generator H π (force H π j x b)) j) e.symm).trans (update_eq_self _ _)
      rw [he])
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_product] at eq
  unfold conditional law
  rw [Finset.expect_comm]
  simpa only [Fintype.expect_const] using eq.symm
