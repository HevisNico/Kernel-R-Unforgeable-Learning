module

public import FreshRow

/-! First moments without assuming independence along a path. Test each
last row against the ball computed after deleting that very row. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.TriSum
open scoped Classical BigOperators
open Function
variable {n m r : ℕ} {j k : Fin m}

def ball (H : Host n m) (j : Fin m) (S : Finset (Fin m)) (r : ℕ) :=
  Finset.univ.filter (Near H j S r)

def touched (H : Host n m) (j : Fin m) (r : ℕ) :=
  Finset.univ.filter fun k => k = j ∨ ∃ a, Near H j ∅ r (H k a)

theorem unchanged (H : Host n m) (ne : k ≠ j) (w : Row n) (r : ℕ) :
    ball (update H k w) j {k} r = ball H j {k} r := by
  ext v
  simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h
    exact h.change (update_of_ne ne.symm _ _).symm fun i hi =>
      (update_of_ne (by simpa using hi : i ≠ k) _ _).symm
  intro h
  exact h.change (update_of_ne ne.symm _ _) fun i hi =>
    update_of_ne (by simpa using hi : i ≠ k) _ _

theorem deletion (H : Host n m) (j k : Fin m) (r : ℕ) :
    ball H j {k} r ⊆ ball H j ∅ r := by
  intro v hv
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hv).2.extend
    (Finset.empty_subset _) le_rfl⟩

theorem count_flags {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] :
    ((Finset.univ.filter P).card:ℝ) = ∑ x, flag (P x) := by
  simp only [flag]
  rw [← Finset.sum_boole]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : P x <;> simp [h]

theorem touched_bound (hn : 5 ≤ n) (j : Fin (2*n)) (r : ℕ) :
    (𝔼 H : Host n (2*n), ((touched H j r).card:ℝ)) ≤
      1 + 10 * (𝔼 H : Host n (2*n), ((ball H j ∅ r).card:ℝ)) := by
  let f := fun (k : Fin (2*n)) (H : Host n (2*n)) =>
    flag (k = j ∨ ∃ a, Near H j ∅ r (H k a))
  let M := 𝔼 H : Host n (2*n), ((ball H j ∅ r).card:ℝ)
  let : Nonempty (Row n) := Function.Embedding.nonempty_of_card_le (by simpa using hn)
  have each (k : Fin (2*n)) :
      (𝔼 H, f k H) ≤ (if k = j then 1 else 0) + 5 * M * (1/n) := by
    by_cases ne : k = j
    · have h : 0 ≤ M := Finset.expect_nonneg fun _ _ => by positivity
      simp only [f,flag,ne,true_or,↓reduceIte,Fintype.expect_const]
      exact le_add_of_nonneg_right (by positivity)
    rw [ite_eq_right ne,zero_add,refresh hn k]
    unfold M
    rw [Finset.mul_expect,Finset.expect_mul]
    refine Finset.expect_le_expect ?_
    intro H _
    let B := ball H j {k} r
    have imp (w : Row n) (h : k = j ∨ ∃ a, Near (update H k w) j ∅ r ((update H k w) k a)) :
        ∃ a, w a ∈ B := by
      obtain ⟨a,u⟩ := h.resolve_left ne
      have g : ∃ b, (update H k w) k b ∈ ball (update H k w) j {k} r := by
        rcases u.erase k with e|⟨d,i,lt,e⟩
        · exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.extend (by simp) le_rfl⟩⟩
        exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.extend (by simp) lt.le⟩⟩
      rwa [unchanged H ne,update_self] at g
    refine (union_bound _ (fun w a => w a ∈ B) imp _ (fun a => touch_one hn a B)).trans ?_
    rw [Fintype.card_fin,Nat.cast_ofNat,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast Finset.card_le_card (deletion H j k r)) (by norm_num)) (by positivity)
  simp only [touched,count_flags,Finset.expect_sum_comm]
  refine (Finset.sum_le_sum (fun k _ => each k)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _),
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change _ ≤ 1 + 10*M
  push_cast
  exact le_of_eq (by field_simp; ring)

theorem ball_bound (hn : 5 ≤ n) (j : Fin (2*n)) (r : ℕ) :
    (𝔼 H : Host n (2*n), ((ball H j ∅ r).card:ℝ)) ≤ 5 * 64^r := by
  let : Nonempty (Row n) := Function.Embedding.nonempty_of_card_le (by simpa using hn)
  induction r with
  | zero =>
    rw [pow_zero,mul_one,← Fintype.expect_const (ι := Host n (2*n)) (5:ℝ)]
    refine Finset.expect_le_expect fun H _ => ?_
    have sub : ball H j ∅ 0 ⊆ Finset.univ.image (H j) := by
      intro v hv
      cases (Finset.mem_filter.mp hv).2 with
      | root a => exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
    exact_mod_cast (Finset.card_le_card sub).trans
      (Finset.card_image_le.trans (by simp : (Finset.univ : Finset (Fin 5)).card ≤ 5))
  | succ r ih =>
    refine le_trans (b := 𝔼 H : Host n (2*n), 5 * ((touched H j r).card:ℝ))
      (Finset.expect_le_expect ?_) ?_
    · intro H _
      have sub : ball H j ∅ (r+1) ⊆
          ((touched H j r) ×ˢ Finset.univ).image (labels H) := by
        intro v hv
        cases (Finset.mem_filter.mp hv).2 with
        | root a => exact Finset.mem_image.mpr ⟨(j,a),by simp [touched],rfl⟩
        | @step _ k _ a b h =>
          exact Finset.mem_image.mpr ⟨(k,b),Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inr ⟨a,h⟩⟩,Finset.mem_univ _⟩,rfl⟩
      have h := (Finset.card_le_card sub).trans Finset.card_image_le
      rw [Finset.card_product,Finset.card_univ,Fintype.card_fin,mul_comm _ 5] at h
      exact_mod_cast h
    rw [← Finset.mul_expect,pow_succ]
    linarith [touched_bound hn j r,one_le_pow₀ (n := r) (by norm_num : (1:ℝ) ≤ 64)]

end GrowingDegree.TriSum
