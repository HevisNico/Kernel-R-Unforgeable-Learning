module

public import EventBounds
public import Mathlib.Tactic.Positivity

/-! Direct comparison with a sample of fixed size. Conditioning the
product measure on a layer only costs a polynomial factor. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.TriSum.Events
open scoped Classical BigOperators
open Real

variable {α : Type} {m : ℕ}

theorem partition {a : ℝ} (ha : 0 ≤ a) (l : List α) (nd : l.Nodup) (A : Event α) :
    (1+a)^l.length * prob (a/(1+a)) l A =
      ∑ s ∈ l.toFinset.powerset, a^s.card * flag (A s) := by
  induction l generalizing A with
  | nil => simp [prob,avg]
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons,Finset.sum_powerset_insert (by simpa using hx),
      List.length_cons,pow_succ,cons,← ih hl A]
    have eq : (∑ s ∈ l.toFinset.powerset, a^(insert x s).card * flag (A (insert x s))) =
        a * ((1+a)^l.length * prob (a/(1+a)) l (up x A)) := by
      rw [ih hl,Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      have ne : x ∉ s := fun h => hx (List.mem_toFinset.mp (Finset.mem_powerset.mp hs h))
      rw [Finset.card_insert_of_notMem ne,pow_succ']
      unfold up; ring
    rw [eq]
    field_simp
    ring

def sample (f : Fin m → α) := Finset.univ.image f

def layer (A : Event α) (m : ℕ) (s : Finset α) := s.card = m ∧ A s

theorem orderings [Fintype α] (A : Event α) (m : ℕ) :
    Fintype.card {f : Fin m → α // Function.Injective f ∧ A (sample f)} ≤
      Fintype.card {s // layer A m s} * m.factorial := by
  let D := {f : Fin m → α // Function.Injective f ∧ A (sample f)}
  let S := fun f : D => (⟨sample f.val,by
    exact ⟨by rw [sample,Finset.card_image_of_injective _ f.property.1,
      Finset.card_univ,Fintype.card_fin],f.property.2⟩⟩ : {s // layer A m s})
  let e := fun s : {s // layer A m s} =>
    Fintype.equivFinOfCardEq (α := ↥s.val) ((Fintype.card_coe _).trans s.property.1)
  let pos := fun (f : D) (i : Fin m) =>
    (⟨f.val i,Finset.mem_image_of_mem f.val (Finset.mem_univ i)⟩ : ↥(S f).val)
  have bij (f : D) : Function.Bijective (fun i => e (S f) (pos f i)) := by
    apply Finite.injective_iff_bijective.mp
    intro i j h
    exact f.property.1 (congrArg Subtype.val ((e (S f)).injective h))
  let code := fun f : D => (S f,Equiv.ofBijective _ (bij f))
  have decode (f : D) (i : Fin m) :
      ((e (code f).1).symm ((code f).2 i)).val = f.val i :=
    congrArg Subtype.val ((e (S f)).symm_apply_apply (pos f i))
  have inj : Function.Injective code := by
    intro f g h
    apply Subtype.ext
    funext i
    rw [← decode f i,h,decode]
  simpa only [Fintype.card_prod,Fintype.card_perm,Fintype.card_fin] using
    Fintype.card_le_of_injective code inj

theorem layer_bound [Fintype α] (A : Event α) (m : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    Fintype.card {s // layer A m s} * a^m ≤
      (1+a)^Fintype.card α * prob (a/(1+a)) Finset.univ.toList A := by
  have g := partition ha (Finset.univ : Finset α).toList (Finset.nodup_toList _) A
  rw [Finset.toList_toFinset,Finset.powerset_univ,Finset.length_toList,Finset.card_univ] at g
  rw [g,Fintype.card_subtype,← nsmul_eq_mul,← Finset.sum_const]
  refine le_trans (Finset.sum_le_sum (g := fun s => a^s.card * flag (A s)) ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun s _ _ => mul_nonneg (pow_nonneg ha _) (flag_nonneg _)))
  intro s hs
  obtain ⟨h,u⟩ := (Finset.mem_filter.mp hs).2
  simp [h,flag,u]

end GrowingDegree.TriSum.Events
