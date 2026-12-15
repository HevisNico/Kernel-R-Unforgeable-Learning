module

public import QuarticStrong

/-! Encode sparse directions by padding supports to full panels. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Quartic
open Cubic (support)
open scoped Classical
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] [Fintype F] {h k : ℕ}

abbrev SparseWord (I F : Type) [Fintype I] [Field F] (h : ℕ) :=
  {v : I → F // (support v).card ≤ h}

theorem sparse_count (hn : h ≤ Fintype.card I) :
    Fintype.card (SparseWord I F h) ≤ (Fintype.card I).choose h * Fintype.card F ^ h := by
  have pad (v : SparseWord I F h) : ∃ D : Panel I h, support v.val ⊆ D.val := by
    obtain ⟨S,sub,size⟩ := Finset.exists_superset_card_eq v.property hn
    exact ⟨⟨S,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,size⟩⟩,sub⟩
  choose D sub using pad
  let order (S : Panel I h) := Fintype.equivFinOfCardEq
    (show Fintype.card ↥S.val = h by rw [Fintype.card_coe,Panel.size])
  let enc : SparseWord I F h → Panel I h × (Fin h → F) := fun v =>
    (D v,fun i => v.val ((order (D v)).symm i).val)
  have read (v : SparseWord I F h) (i : I) (hi : i ∉ (D v).val) : v.val i = 0 := by
    by_contra ne
    exact hi (sub v (by simp [support,ne]))
  let dec (p : Panel I h × (Fin h → F)) (i : I) :=
    if hi : i ∈ p.1.val then p.2 (order p.1 ⟨i,hi⟩) else 0
  have recover (v : SparseWord I F h) : dec (enc v) = v.val := by
    funext i
    by_cases hi : i ∈ (D v).val
    · simp [dec,enc,hi]
    simp [dec,enc,hi,read v i hi]
  have inj : Function.Injective enc := fun v w e => Subtype.ext
    ((recover v).symm.trans ((congrArg dec e).trans (recover w)))
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Panel,Fintype.card_coe,
    Finset.card_powersetCard,Finset.card_univ] using Fintype.card_le_of_injective enc inj

theorem restriction_count (hn : 4*k ≤ Fintype.card I) :
    Fintype.card (Restriction I F k) ≤ (Fintype.card I).choose (4*k) ^ 4 *
      Fintype.card F ^ (2*(4*k)) := by
  let enc : Restriction I F k → SparseWord I F (4*k) × SparseWord I F (4*k) ×
      Panel I (4*k) × Panel I (4*k) := fun ⟨(v,w,U,W),_,_,_,sv,sw,u,z,_⟩ =>
    (⟨v,sv⟩,⟨w,sw⟩,⟨U,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,u⟩⟩,
      ⟨W,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,z⟩⟩)
  have inj : Function.Injective enc := by
    let dec := fun p : SparseWord I F (4*k) × SparseWord I F (4*k) ×
      Panel I (4*k) × Panel I (4*k) => (p.1.val,p.2.1.val,p.2.2.1.val,p.2.2.2.val)
    exact fun _ _ e => Subtype.ext (congrArg dec e)
  have c := Fintype.card_le_of_injective enc inj
  simp only [Fintype.card_prod,Panel,Fintype.card_coe,Finset.card_powersetCard,
    Finset.card_univ] at c
  have s := sparse_count (F := F) hn
  refine c.trans ((Nat.mul_le_mul s (Nat.mul_le_mul_right _ s)).trans_eq ?_)
  rw [mul_comm 2 (4*k),pow_mul]
  ring

end ProbeBounds.Quartic
