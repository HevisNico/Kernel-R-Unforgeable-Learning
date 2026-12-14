module

public import TripleProjection

/-! The finite product bound with arbitrary pins. Every exception
set must have two private slots in each nonempty subset. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.Triple
open Words Function
open scoped Classical BigOperators

variable {n m R d : ℕ} {H : Host n m} {j : Fin m} {B : Finset (Fin m)}

def Private (H : Host n m) (C : Finset (Fin m)) (j : Fin m) (i : Fin 3) :=
  ∀ k ∈ C, k ≠ j → ∀ u, H k u ≠ H j i

def Two (H : Host n m) (B : Finset (Fin m)) :=
  ∀ C ⊆ B, C.Nonempty → ∃ j ∈ C, ∃ i t, i ≠ t ∧ Private H C j i ∧ Private H C j t

theorem pivot {i} (h : Private H B j i) : Pivot (eval H) B (H j i) j := by
  constructor
  · intro x
    apply Finite.injective_iff_bijective.mp
    intro a b eq
    fin_cases i <;> simp [eval,EmbeddingLike.apply_eq_iff_eq] at eq <;> exact eq
  · intro x a k hk ne
    simp [eval,update_of_ne,h k hk ne]

theorem peelable (h : Two H B) (π : Pin n) : Peelable (generator H π) B := by
  cases π with
  | none =>
    intro C sub ne
    obtain ⟨j,hj,i,_,_,hi,_⟩ := h C sub ne
    exact ⟨j,hj,_,pivot hi⟩
  | some p =>
    apply after_pin (eval H) B _ p.1 p.2
    intro C sub ne
    obtain ⟨j,hj,i,t,diff,u,w⟩ := h C sub ne
    exact ⟨_,_,(H j).injective.ne diff,⟨j,hj,pivot u⟩,⟨j,hj,pivot w⟩⟩

def Fools (H : Host n m) (d : ℕ) (δ : ℝ) :=
  ∀ (π : Pin n) (T : Seed m → Bool), Poly coord d T →
    |law (generator H π) T - uniform T| ≤ δ

def exceptions (H : Host n m) (R : ℕ) (π : Pin n) :=
  Finset.univ.filter fun k => ¬ (Clean H k R ∧ Far H k R π)

theorem finite_peel (hd : 2 ≤ d) (room : 59 * 4^TriSum.needed d ≤ 2^R)
    (exc : ∀ π, Peelable (generator H π) (exceptions H R π)) :
    Fools H d (m*(1/2:ℝ)^d) := by
  intro π T ht
  let G := Finset.univ.filter fun k => Clean H k R ∧ Far H k R π
  have good (k) (hk : k ∈ G.toList) := (Finset.mem_filter.mp (Finset.mem_toList.mp hk)).2
  have cov : ∀ k, k ∈ exceptions H R π ∨ k ∈ G.toList := by
    intro k
    simp [exceptions,G,or_comm]
    exact fun _ => em _
  refine (generator_bound _ _ (exc π) G.toList cov coord d
    (fun _ => (1/2:ℝ)^d) (fun k _ => closed k) (conditional H π)
    (fun k hk => split_law H π k ((good k hk).2 _ (.root 0)))
    (fun k hk => conditional_gap (good k hk).1 (good k hk).2 hd room) T ht).trans ?_
  rw [List.map_const',List.sum_replicate,Finset.length_toList,nsmul_eq_mul]
  have len : G.card ≤ m := by simpa using G.card_le_univ
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast len) (by positivity)

theorem finite_B (hd : 2 ≤ d) (room : 59 * 4^TriSum.needed d ≤ 2^R)
    (exc : ∀ π, Two H (exceptions H R π)) :
    Fools H d (m*(1/2:ℝ)^d) :=
  finite_peel hd room fun π => peelable (exc π) π

def Ranked (H : Host n m) (B : Finset (Fin m)) :=
  ∃ rank : Fin m → ℕ, ∀ j ∈ B, ∃ u v : Fin 3, u ≠ v ∧
    ∀ i, i = u ∨ i = v → ∀ k ∈ B, k ≠ j → ∀ w, H k w = H j i → rank j < rank k

theorem Ranked.two (h : Ranked H B) : Two H B := by
  obtain ⟨rank,children⟩ := h
  intro C sub ne
  obtain ⟨j,hj,top⟩ := Finset.exists_max_image C rank ne
  obtain ⟨u,v,uv,good⟩ := children j (sub hj)
  have both (i : Fin 3) (hi : i = u ∨ i = v) : Private H C j i :=
    fun k hk nk w eq => (top k hk).not_gt (good i hi k (sub hk) nk w eq)
  exact ⟨j,hj,u,v,uv,both u (.inl rfl),both v (.inr rfl)⟩

end GrowingDegree.Triple
