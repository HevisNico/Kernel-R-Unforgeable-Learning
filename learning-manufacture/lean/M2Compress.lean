module

public import M2Sparse

/-! A sparse linear map cannot erase a nonzero light input. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Deletion
open Binary Quartic
open scoped BigOperators Classical

variable {q : ℕ} [Fact q.Prime]

def support {n : ℕ} (x : Word q n) := Finset.univ.filter fun i => x i ≠ 0
variable {n : ℕ}

omit [Fact q.Prime] in
theorem singleton_row {X Y : Type} [DecidableEq Y] (s : Finset X) (b : X → Y)
    (many : s.card < 2*(s.image b).card) :
    ∃ j ∈ s.image b, (s.filter fun i => b i = j).card = 1 := by
  by_contra! h
  have bound (j : Y) (hj : j ∈ s.image b) : 2 ≤ (s.filter fun i => b i = j).card := by
    have ne := h j hj
    obtain ⟨i,u,v⟩ := Finset.mem_image.mp hj
    have := Finset.card_pos.mpr (show (s.filter fun i => b i = j).Nonempty from
      ⟨i,Finset.mem_filter.mpr ⟨u,v⟩⟩)
    omega
  have z := Finset.sum_fiberwise_of_maps_to (s := s) (t := s.image b) (g := b)
    (fun _ hi => Finset.mem_image_of_mem _ hi) (fun _ => (1:ℕ))
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at z
  have v := Finset.sum_le_sum bound
  rw [z,Finset.sum_const,smul_eq_mul] at v
  omega

def compress (b : Scatter n) : Word q (4*n) →ₗ[ZMod q] Word q n where
  toFun x j := ∑ i : Edges n, if b i = j then x i.1 else 0
  map_add' x y := by
    funext j
    simp only [Pi.add_apply,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    split <;> simp
  map_smul' c x := by
    funext j
    simp [Finset.mul_sum,mul_ite]

theorem survives {b : Scatter n} (h : Expands b) {x : Word q (4*n)} (nz : x ≠ 0)
    (light : 1024*(support x).card ≤ n) : compress (q := q) b x ≠ 0 := by
  have ne : (support x).Nonempty := by
    obtain ⟨i,e⟩ := Function.ne_iff.mp nz
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩
  let s := support x ×ˢ (Finset.univ : Finset (Fin 8))
  have a : s.card < 2*(s.image b).card := by
    have g := h _ ne light
    rw [show s.card = (support x).card*8 by simp [s]]
    unfold s
    omega
  obtain ⟨j,_,z⟩ := singleton_row s b a
  obtain ⟨i,eq⟩ := Finset.card_eq_one.mp z
  have hi := Finset.mem_filter.mp (show i ∈ s.filter fun t => b t = j by simp [eq])
  intro bad
  have e : (compress (q := q) b x) j = x i.1 := by
    change (∑ t : Edges n, if b t = j then x t.1 else 0) = _
    rw [Finset.sum_eq_single i,ite_eq_left hi.2]
    · intro t _ ht
      split
      next f =>
        by_contra nn
        have g : t ∈ s.filter fun t => b t = j := by simp [s,support,nn,f]
        rw [eq,Finset.mem_singleton] at g
        exact ht g
      rfl
    simp
  rw [bad,Pi.zero_apply] at e
  exact (Finset.mem_filter.mp (Finset.mem_product.mp hi.1).1).2 e.symm

end ProbeBounds.Time.Deletion
