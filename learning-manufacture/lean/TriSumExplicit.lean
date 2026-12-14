module

public import TriSumRouting

/-! The deterministic encoding argument of §7. Linear classes and
oriented exceptional forests are structural assumptions on the host. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.TriSum
open Masks
open scoped Classical BigOperators

variable {n m d : ℕ}

/-- A linear-class vertex saves one step. No probability estimate on
the activation of product rows is required. -/
theorem two_steps {V : Type*} (T : Requests V) (L : V → Prop)
    (step : ∀ p a, T.activeRow p a → ¬ L p ∧ ∃ i, L (a i))
    (r t : ℕ) (p : V) (room : 2*t ≤ r ∨ (L p ∧ 2*t ≤ r+1)) :
    feasible T r t p := by
  induction r generalizing t p with
  | zero =>
    cases t with
    | zero => simp [feasible]
    | succ t => omega
  | succ r ih =>
    cases t with
    | zero => simp [feasible]
    | succ t =>
      rw [feasible]
      constructor
      · intro a _ i
        exact ih t (a i) (.inl (by omega))
      · intro a ha
        obtain ⟨neg,i,hi⟩ := step p a ha
        have h := room.resolve_right (fun h => neg h.1)
        exact ⟨i,ih (t+1) (a i) (.inr ⟨hi,h⟩)⟩

def Ranked (H : Host n m) (B : Finset (Fin m)) :=
  ∃ rank : Fin m → ℕ, ∀ j ∈ B, ∃ u v : Fin 5, u ≠ v ∧
    ∀ i, i = u ∨ i = v → i.val < 3 ∧
      ∀ k ∈ B, k ≠ j → ∀ w, H k w = H j i → rank j < rank k

theorem Ranked.peelable {H : Host n m} {B : Finset (Fin m)}
    (h : Ranked H B) (pin : Pin n) : Peelable (generator H pin) B := by
  obtain ⟨rank,children⟩ := h
  have two : ∀ C ⊆ B, C.Nonempty → ∃ i k, i ≠ k ∧
      (∃ j ∈ C, Pivot (eval H) C i j) ∧ (∃ j ∈ C, Pivot (eval H) C k j) := by
    intro C sub ne
    obtain ⟨j,hj,top⟩ := Finset.exists_max_image C rank ne
    obtain ⟨u,v,uv,good⟩ := children j (sub hj)
    have pivot (i) (hi : i = u ∨ i = v) : Pivot (eval H) C (H j i) j := by
      refine pivot_of_available H C (⟨j,hj⟩,i)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(good i hi).1,?_⟩)
      rintro ⟨⟨k,hk⟩,w⟩ e
      change H k w = H j i at e
      have eq : k = j := by
        by_contra nk
        exact (top k hk).not_gt ((good i hi).2 k (sub hk) nk w e)
      subst k
      rw [(H j).injective e]
    exact ⟨H j u,H j v,(H j).injective.ne uv,⟨j,hj,pivot u (.inl rfl)⟩,
      ⟨j,hj,pivot v (.inr rfl)⟩⟩
  cases pin with
  | none =>
    intro C sub ne
    obtain ⟨i,_,_,⟨j,hj,p⟩,_⟩ := two C sub ne
    exact ⟨j,hj,i,p⟩
  | some pb => exact after_pin _ _ two pb.1 pb.2

def ClassPlan (P : Plan n) (d : ℕ) :=
  2 * needed d ≤ P.height ∧ ∃ L : Fin n → Prop,
    ∀ s p a, (P.tree s).activeRow p a → ¬ L p ∧ ∃ i, L (a i)

theorem ClassPlan.success {P : Plan n} (h : ClassPlan P d) (s : Seed n) :
    fails P d s = false := by
  obtain ⟨room,L,step⟩ := h
  simp [fails,two_steps (P.tree s) L (step s) P.height (needed d) P.start (.inl room)]

/-- The sharper deterministic advantage bound. Only the exceptional
rows for the given pin need a rank. Their number is unrestricted. -/
theorem deterministic_bound {H : Host n (2*n)} (P : Fin (2*n) → Plan n)
    (hd : 2 ≤ d) (classes : ∀ j, Fits (P j) H none j → ClassPlan (P j) d)
    (forest : ∀ pin, Ranked H (exceptions H P pin)) :
    Fools H d (2*n*(1/2:ℝ)^d) := by
  obtain ⟨t,ht,eq⟩ := Signal.compile _ (logarithmic_depth d (by omega))
  intro pin T test
  let G := Finset.univ.filter fun i => Fits (P i) H pin i
  have fit (i) (hi : i ∈ G.toList) := (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2
  have cover : ∀ j, j ∈ exceptions H P pin ∨ j ∈ G.toList := by
    intro j
    simp [exceptions,G,or_comm]
    exact em _
  refine (generator_bound _ _ ((forest pin).peelable pin) G.toList cover coord d
    (fun _ => (1/2:ℝ)^d) (fun i _ => closed i) (conditional H pin)
    (fun i hi => split_law H pin i (fit i hi).unfixed) ?_ T test).trans ?_
  · intro j hj U hu a b
    have pr := ball_projection (P j) (fit j hj) t ht eq
    have ok := (classes j (forget_pin (fit j hj))).success
    have gap := conditional_gap H pin j (read d) (hard d) (xorMaj_balanced _ _)
      _ _ pr (by positivity) (correlation_proved d hd) U hu a b
    simpa [ok,bit] using gap
  rw [List.map_const',List.sum_replicate,Finset.length_toList,nsmul_eq_mul]
  have len : G.card ≤ 2*n := by simpa using G.card_le_univ
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast len) (by positivity)

end GrowingDegree.TriSum
