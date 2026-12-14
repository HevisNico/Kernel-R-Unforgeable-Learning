module

public import QuarticRank

/-! A single ordered coefficient controls one entry of the restricted polar map. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Quartic
open Cubic (support mask)
open scoped Classical
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F]

def extend (U : Finset I) : (↥U → F) →ₗ[F] (I → F) where
  toFun x i := if h : i ∈ U then x ⟨i,h⟩ else 0
  map_add' x y := by funext i; by_cases h : i ∈ U <;> simp [h]
  map_smul' c x := by funext i; by_cases h : i ∈ U <;> simp [h]

def readout (W : Finset I) : ((I → F) →ₗ[F] F) →ₗ[F] (↥W → F) where
  toFun l j := l (Pi.single j.val 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def block (v w : I → F) (U W : Finset I) :
    Tensor I F →ₗ[F] ((↥U → F) →ₗ[F] (↥W → F)) where
  toFun C := (readout W).comp ((mixed C v w U W).comp (extend U))
  map_add' C D := by
    ext x j
    simp [readout,mixed,polar,add_mul,Finset.sum_add_distrib]
  map_smul' a C := by
    ext x j
    simp [readout,mixed,polar,Finset.mul_sum,mul_assoc]

theorem block_rank (v w : I → F) (U W : Finset I) (C : Tensor I F) :
    Module.finrank F (block v w U W C).range ≤ Module.finrank F (mixed C v w U W).range := by
  let L := mixed C v w U W
  change Module.finrank F ((readout W).comp (L.comp (extend U))).range ≤ _
  rw [LinearMap.range_comp]
  exact (Submodule.finrank_map_le _ _).trans
    (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _))

variable {v w : I → F} {U W : Finset I}

theorem pivot (hv : (support v).Nonempty) (hw : (support w).Nonempty)
    (ne : support v ≠ support w) :
    ∃ s ∈ support v ∪ support w, ∃ t ∈ support v ∪ support w, v s * w t + w s * v t ≠ 0 := by
  by_cases sub : support v ⊆ support w
  · obtain ⟨s,hs,ns⟩ := Finset.not_subset.mp (mt (Finset.Subset.antisymm sub) ne)
    obtain ⟨t,ht⟩ := hv
    refine ⟨s,Finset.mem_union_right _ hs,t,Finset.mem_union_left _ ht,?_⟩
    simp [support] at hs ns ht
    simp [ns,hs,ht]
  obtain ⟨s,hs,ns⟩ := Finset.not_subset.mp sub
  obtain ⟨t,ht⟩ := hw
  refine ⟨s,Finset.mem_union_left _ hs,t,Finset.mem_union_right _ ht,?_⟩
  simp [support] at hs ns ht
  simp [ns,hs,ht]

theorem entry (dis : Disjoint U W) (hu : Disjoint U (support v ∪ support w))
    (hw : Disjoint W (support v ∪ support w))
    {s t : I} (hs : s ∈ support v ∪ support w) (ht : t ∈ support v ∪ support w)
    (i : ↥U) (j : ↥W) (a : F) (x : ↥U → F) (l : ↥W) :
    block v w U W (Pi.single (i.val,j.val,s,t) a) x l =
      if l = j then a * (v s * w t + w s * v t) * x i else 0 := by
  have us := Finset.disjoint_right.mp hu hs
  have ut := Finset.disjoint_right.mp hu ht
  have ws := Finset.disjoint_right.mp hw hs
  have wt := Finset.disjoint_right.mp hw ht
  have uj := Finset.disjoint_right.mp dis j.property
  have wi := Finset.disjoint_left.mp dis i.property
  simp only [block,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.comp_apply,readout,
    mixed,LinearMap.mk₂_apply,polar,Pi.single_apply,ite_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  by_cases e : l = j
  · subst l
    simp [polarTerm,Cubic.six,mask,extend,us,ut,ws,wt,uj,wi,i.property,j.property]
    ring
  have h : j.val ≠ l.val := fun a => e (Subtype.ext a.symm)
  simp [polarTerm,Cubic.six,mask,extend,us,ut,ws,wt,uj,wi,i.property,j.property,
    e,h]

theorem block_onto (hv : (support v).Nonempty) (hw : (support w).Nonempty)
    (ne : support v ≠ support w) (dis : Disjoint U W)
    (hu : Disjoint U (support v ∪ support w)) (hw' : Disjoint W (support v ∪ support w)) :
    Function.Surjective (block v w U W) := by
  obtain ⟨s,hs,t,ht,h⟩ := pivot hv hw ne
  intro M
  refine ⟨∑ i : ↥U, ∑ j : ↥W, Pi.single (i.val,j.val,s,t)
    (M (Pi.single i 1) j / (v s * w t + w s * v t)),?_⟩
  apply LinearMap.ext
  intro x
  funext l
  simp only [map_sum,LinearMap.sum_apply,Finset.sum_apply,entry dis hu hw' hs ht,
    div_mul_cancel₀ _ h,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have e : (∑ i : ↥U, x i • (Pi.single i 1 : ↥U → F)) = x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv => rhs; rw [← e,map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]

end ProbeBounds.Quartic
