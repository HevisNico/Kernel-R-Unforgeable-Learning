module

public import M2Probe

/-! A nonzero frequency on the ternary output vector reduces to a single word at unchanged cost. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Deletion
open Binary Quartic
open scoped BigOperators Classical

variable {n e S T : ℕ} {Q J A : Type} {δ : ℝ} {f : Vec n → Trit}

def Hard (f : Vec n → Trit) (S T : ℕ) (δ : ℝ) :=
  ∀ {Q : Type} [Fintype Q] (P : Program (Fin n) Trit Q) (out : Q → ℂ) (χ : AddChar Trit ℂ),
    Fintype.card Q ≤ 2^S → (∀ q, ‖out q‖ ≤ 1) → χ ≠ 0 →
    ‖𝔼 w, out (P.state w T) * χ (f w)‖ ≤ δ

def phase : AddChar Trit ℂ := ZMod.stdAddChar

theorem faithful : phase ≠ 0 := by
  intro h
  have e : phase 1 = phase 0 := by rw [h]; rfl
  exact one_ne_zero (ZMod.injective_stdAddChar e)

abbrev Dual (e : ℕ) := Vec e →ₗ[Trit] Trit

def component (L : Dual e) (j : Fin e) : AddChar Trit ℂ :=
  phase.compAddMonoidHom {
    toFun := fun z => L (Pi.single j z)
    map_zero' := by simp
    map_add' := by intros; rw [Pi.single_add,map_add] }

theorem some_component {L : Dual e} (ne : L ≠ 0) : ∃ j, component L j ≠ 0 := by
  by_contra! h
  apply ne
  apply LinearMap.ext
  intro x
  have u (i : Fin e) : L (Pi.single i (x i)) = 0 := by
    have eq : component L i (x i) = component L i 0 := by rw [h]; rfl
    have b : L (Pi.single i (x i)) = L (Pi.single i 0) := ZMod.injective_stdAddChar eq
    simpa using b
  have e : ∑ i, Pi.single i (x i) = x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  exact (congrArg L e).symm.trans (by simp [map_sum,u])

theorem resample (i : Fin e) (g : Data e n → ℂ) :
    (𝔼 x, g x) = 𝔼 x, 𝔼 w, g (Function.update x i w) := by
  let swap : Data e n × Vec n → Data e n × Vec n :=
    fun p => (Function.update p.1 i p.2,p.1 i)
  have inv : Function.Involutive swap := by
    rintro ⟨x,w⟩
    simp [swap]
  have z := Fintype.expect_equiv inv.toPerm (fun p => g (Function.update p.1 i p.2))
    (fun p => g p.1) (fun _ => rfl)
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_product] at z
  simpa only [Fintype.expect_const] using z.symm

def outputs (f : Vec n → Trit) (x : Data e n) : Vec e := fun j => f (x j)

variable [Fintype Q]

theorem frequency_bound {view : Data e n → J → A} (loc : Local view)
    (hard : Hard f S T δ) (P : Program J A Q) (hw : Fintype.card Q ≤ 2^S)
    (out : Q → ℂ) (unit : ∀ q, ‖out q‖ ≤ 1) {L : Dual e} (ne : L ≠ 0) :
    ‖𝔼 x, out (P.state (view x) T) * phase (L (outputs f x))‖ ≤ δ := by
  obtain ⟨i,hi⟩ := some_component ne
  rw [resample i]
  refine (norm_avg _).trans (Finset.expect_le Finset.univ_nonempty fun x _ => ?_)
  let b := Function.update (outputs f x) i 0
  have eq (w : Vec n) : outputs f (Function.update x i w) = b + Pi.single i (f w) := by
    funext j
    by_cases h : j = i <;> simp [h,b,outputs]
  have h := hard (loc.read P x i) (fun q => out q * phase (L b)) (component L i)
    hw (fun q => by rw [norm_mul,phase.norm_apply,mul_one]; exact unit q) hi
  simp_rw [Local.state] at h
  simp_rw [eq,map_add,AddChar.map_add_eq_mul,← mul_assoc]
  exact h

end ProbeBounds.Time.Deletion
