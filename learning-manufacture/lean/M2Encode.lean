module

public import M2Sum

/-! Recursive rate-one-half encoder with linear gate and wire count. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Deletion
open Binary Quartic
open scoped BigOperators Classical

variable {q : ℕ} [Fact q.Prime]

abbrev Encoder (q n : ℕ) := Word q n →ₗ[ZMod q] Word q (2*n)
variable {n d : ℕ}

def Code (E : Encoder q n) := ∀ x, x ≠ 0 → Dense (E x)

def Efficient (d : ℕ) (E : Encoder q n) :=
  ∀ {N : ℕ} (G : Graph q N) (x : Word q N → Word q n), G.Has (fun _ => 0) →
    (∀ i, G.Has (fun z => x z i)) →
    ∃ H, Within G H ((100+10*d)*n) ∧ ∀ j, H.Has (fun z => E (x z) j)

def joinIndex (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2*m) :=
  finSumFinEquiv.trans (finCongr (by omega))

def joinWords (A B : Word q n →ₗ[ZMod q] Word q n) : Encoder q n where
  toFun x i := Sum.elim (A x) (B x) ((joinIndex n).symm i)
  map_add' x y := by
    funext i
    cases h : (joinIndex n).symm i <;> simp [h]
  map_smul' a x := by
    funext i
    cases h : (joinIndex n).symm i <;> simp [h]

theorem weight_le {m : ℕ} (x : Word q n) (y : Word q m) (i : Fin n → Fin m)
    (inj : Function.Injective i) (eq : ∀ j, y (i j) = x j) :
    (support x).card ≤ (support y).card := by
  rw [← Finset.card_image_of_injective _ inj]
  refine Finset.card_le_card ?_
  intro k hk
  obtain ⟨j,h,rfl⟩ := Finset.mem_image.mp hk
  simpa [support,eq] using h

theorem encoder_step (hq : q = 2 ∨ q = 3) [NeZero n] (gd : rate^d ≤ 1/24) (E : Encoder q n)
    (codeE : Code E) (fast : Efficient d E) :
    ∃ A : Encoder q (4*n), Code A ∧ Efficient d A := by
  obtain ⟨b,hb⟩ := scatter_exists n
  obtain ⟨g,hg⟩ := rows_exist hq n gd
  let B := (amplify g).comp (E.comp (compress (q := q) b))
  let A := joinWords LinearMap.id B
  refine ⟨A,?_,?_⟩
  · intro x nz
    unfold Dense
    by_cases h : 1024*(support x).card ≤ n
    · have a := hg _ (codeE _ (survives hb nz h))
      change n ≤ 1024*(support (B x)).card at a
      have u := weight_le (B x) (A x) ((joinIndex _ ) ∘ Sum.inr)
        ((joinIndex _).injective.comp Sum.inr_injective) (by intro i; simp [A,joinWords])
      omega
    have u := weight_le x (A x) ((joinIndex _) ∘ Sum.inl)
      ((joinIndex _).injective.comp Sum.inl_injective) (by intro i; simp [A,joinWords])
    omega
  intro N G x z hx
  obtain ⟨H,u,hy⟩ := build_compress (q := q) b x z hx
  obtain ⟨J,v,hj⟩ := fast H _ (u.1 z) hy
  obtain ⟨U,w,hu⟩ := build_amplify g _ (v.1 (u.1 z)) hj
  have t := (u.trans v).trans w
  refine ⟨U,t.mono (by nlinarith),?_⟩
  intro i
  obtain ⟨j,rfl⟩ := (joinIndex _).surjective i
  cases j with
  | inl j => simpa [A,joinWords] using t.1 (hx j)
  | inr j => simpa [A,joinWords,B] using hu j

theorem encoder (hq : q = 2 ∨ q = 3) (gd : rate^d ≤ 1/24) (t : ℕ) :
    ∃ E : Encoder q (4^t), Code E ∧ Efficient d E := by
  induction t with
  | zero =>
    rw [pow_zero]
    let E : Encoder q 1 := {
      toFun := fun x _ => x 0
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
    refine ⟨E,?_,?_⟩
    · intro x nz
      have h : x 0 ≠ 0 := fun u => nz (funext fun i => by rw [Subsingleton.elim i 0]; exact u)
      simp [Dense,E,support,h]
    intro N G x _ hx
    exact ⟨G,(Within.refl G).mono (Nat.zero_le _),fun _ => hx 0⟩
  | succ t ih =>
    rw [pow_succ']
    obtain ⟨E,h,f⟩ := ih
    exact encoder_step hq gd E h f

end ProbeBounds.Time.Deletion
