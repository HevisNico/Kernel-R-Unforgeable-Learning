module

public import CubeLaw

/-! Freeze the last three entries of each block. The first entry
is a right translate of a free letter, and the centre is a right
translate of the closing letter of the product fibre. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.Cube
open Words Chains
open scoped BigOperators

abbrev Core (l : ℕ) := Option (Fin l × Fin 4)
abbrev Side := A × A × A
abbrev Input (l : ℕ) := Fin l → Chains.Seed A
abbrev Data (l : ℕ) := (Fin l → Rows A) × A

variable {l d : ℕ}

def four (u : Rows A) : Fin 4 → A := ![u.1,u.2.1,u.2.2.1,u.2.2.2]

def pack (l : ℕ) : Data l ≃ (Core l → A) where
  toFun p
    | none => p.2
    | some (i,a) => four (p.1 i) a
  invFun y := (fun i => (y (some (i,0)),y (some (i,1)),y (some (i,2)),y (some (i,3))),y none)
  left_inv _ := rfl
  right_inv y := by
    funext j
    rcases j with _|⟨i,a⟩
    · rfl
    fin_cases a <;> rfl

def blocks (s : Fin l → Side) (u : Fin l → A) : Fin l → Rows A :=
  fun i => (u i * (s i).1,s i)

def suffix : (l : ℕ) → (Fin l → Side) → A
  | 0,_ => 1
  | l+1,s => suffix l (Fin.tail s) * ((s 0).2.1⁻¹ * (s 0).2.2)

theorem factor (s : Fin l → Side) (u : Fin l → A) (e : A) :
    word l (blocks s u) e = Words.prod l u * e * suffix l s := by
  induction l with
  | zero => simp [word,Words.prod,suffix]
  | succ l ih =>
    rw [word,Words.prod,suffix]
    have h : Fin.tail (blocks s u) = blocks (Fin.tail s) (Fin.tail u) := rfl
    rw [h,ih]
    simp [blocks,mul_assoc]

def unfoldWord (l : ℕ) : (Fin l → Side) × Tuple l ≃ Data l where
  toFun z := (blocks z.1 z.2.1,z.2.2*(suffix l z.1)⁻¹)
  invFun p := (fun i => (p.1 i).2,fun i => (p.1 i).1*(p.1 i).2.1⁻¹,
    p.2 * suffix l (fun i => (p.1 i).2))
  left_inv := by
    rintro ⟨s,u,e⟩
    simp [blocks]
  right_inv := by
    rintro ⟨w,e⟩
    apply Prod.ext
    · funext i; simp [blocks]
    simp

def splitBlocks (l : ℕ) :
    (Fin l → Chains.Block A) ≃ ((Fin l → Side) × (Fin l → A)) × (Fin l → A × A) where
  toFun z := ((fun i => (z i).1.2,fun i => (z i).1.1*(z i).1.2.1⁻¹),fun i => (z i).2)
  invFun p := fun i => (blocks p.1.1 p.1.2 i,p.2 i)
  left_inv := by intro z; funext i; simp [blocks]
  right_inv := by rintro ⟨⟨s,u⟩,r⟩; simp [blocks]

def sample (l : ℕ) (g : A) := (chainEquiv l g g).trans (splitBlocks l)

theorem sampling (g : A) (x : Input l) :
    output l g x =
      unfoldWord l ((sample l g x).1.1,close l (g^3) (sample l g x).1.2) := by
  let s := (sample l g x).1.1
  let u := (sample l g x).1.2
  have h : rows l g g x = blocks s u := by
    funext i
    change _ = ((rows l g g x i).1 * (rows l g g x i).2.1⁻¹ * (rows l g g x i).2.1,
      (rows l g g x i).2)
    rw [inv_mul_cancel_right]
  refine Prod.ext h ?_
  have eq := recover l g x
  change word l (rows l g g x) (output l g x).2 = _ at eq
  rw [h,factor] at eq
  change (output l g x).2 = (Words.prod l u)⁻¹ * g^3 * (suffix l s)⁻¹
  rw [← eq]
  group

end GrowingDegree.Cube
