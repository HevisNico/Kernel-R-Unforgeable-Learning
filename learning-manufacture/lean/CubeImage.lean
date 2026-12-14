module

public import CubeSeed

/-! A group word using only output projections, multiplication and
inversion witnesses separation. Constant seeds give the converse. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.Cube
open Words Triple

inductive IsWord {m : ℕ} : (Seed m → A) → Prop
  | read (j : Fin m) : IsWord (fun y => y j)
  | mul {f g} : IsWord f → IsWord g → IsWord (fun y => f y * g y)
  | inv {f} : IsWord f → IsWord (fun y => (f y)⁻¹)

variable {l m n R : ℕ} {F : Sheets (Fin (count l))}

theorem recursive_word (r : Seed m → Fin l → Chains.Rows A) (e : Seed m → A)
    (rows : ∀ i a, IsWord (fun y => four (r y i) a)) (central : IsWord e) :
    IsWord (fun y => Chains.word l (r y) (e y)) := by
  induction l with
  | zero => exact central
  | succ l ih =>
    have inner := ih (fun y => Fin.tail (r y)) (fun i a => rows i.succ a)
    exact ((rows 0 0).mul (rows 0 1).inv |>.mul inner).mul ((rows 0 2).inv.mul (rows 0 3))

def extract (l : ℕ) (y : Seed (40*l+4)) :=
  (pack l).symm (fun i => y (index l (.inl i)))

def decoder (l : ℕ) (y : Seed (40*l+4)) :=
  Chains.word l (extract l y).1 (extract l y).2

theorem word (l : ℕ) : IsWord (decoder l) := by
  apply recursive_word (fun y => (extract l y).1) (fun y => (extract l y).2)
  · intro i a
    fin_cases a
    · exact .read (index l (.inl (some (i,0))))
    · exact .read (index l (.inl (some (i,1))))
    · exact .read (index l (.inl (some (i,2))))
    exact .read (index l (.inl (some (i,3))))
  exact .read (index l (.inl none))

theorem decode (hl : 0 < l) (g : Sheets.Good F (Aux.bound R))
    (x : Seed (30*l+3)) :
    decoder l (eval (Cube.host hl g) x) = (x (designated l))^3 := by
  obtain ⟨⟨z,s⟩,rfl⟩ := (coins l).surjective x
  have eq : extract l (eval (Cube.host hl g) (coins l (z,s))) = Chains.output l z s.1 := by
    apply (pack l).injective
    rw [extract,Equiv.apply_symm_apply]
    funext j
    exact read_host hl g none z s (.inl j)
  rw [decoder,eq,Chains.recover,designated,read]
  rfl

def image (H : Host n m) (z : Fin n) (a : A) :=
  Set.range (generator H (some (z,a)))

theorem disjoint {H : Host n m} {z : Fin n} {f : Seed m → A}
    (h : ∀ x, f (eval H x) = (x z)^3) (a b : A) :
    Disjoint (image H z a) (image H z b) ↔ a^3 ≠ b^3 := by
  rw [Set.disjoint_left]
  constructor
  · intro sep eq
    have same : generator H (some (z,a)) (fun _ => a) =
        generator H (some (z,b)) (fun _ => b) := by
      funext k
      have u (v : A) : applyPin (some (z,v)) (fun _ => v) = fun _ => v :=
        Function.update_eq_self _ _
      simp only [generator,u,eval]
      simpa [pow_succ] using eq
    exact sep ⟨_,rfl⟩ ⟨_,same.symm⟩
  rintro ne _ ⟨x,rfl⟩ ⟨y,e⟩
  apply ne
  simpa [generator,h,applyPin] using congrArg f e.symm

end GrowingDegree.Cube
