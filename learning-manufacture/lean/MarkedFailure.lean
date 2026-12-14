module

public import MarkedRows

/-! Failure witnesses use disjoint sets of marked rows. The product
measure bound is the very same cubic recurrence as in §4. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.TriSum.Marked
open Events Real
open scoped Classical

variable {n : ℕ}

abbrev Family (n : ℕ) := Fin n → Event (Cell n)
abbrev Lin := Fin 3 × Bool

def slot (i : Fin 3) : Fin 5 := ⟨i.val,by omega⟩
def factor (i : Fin 2) : Fin 5 := ⟨3+i.val,by omega⟩

def oneChild (F : Family n) (i : Lin) (c : Cell n) : Event (Cell n) :=
  fun s => ∃ j : Fin 4, F (c.1 ((slot i.1).succAbove j)) s

def three (F : Family n) (c : Cell n) : Event (Cell n) :=
  both (F (c.1 0)) (both (F (c.1 1)) (F (c.1 2)))

def linearBad (F : Family n) (v : Fin n) (i : Lin) : Event (Cell n) :=
  fun s => ∃ c ∈ bucket v (slot i.1) i.2, both (hit c) (oneChild F i c) s

def productBad (F : Family n) (v : Fin n) (i : Fin 2) : Event (Cell n) :=
  fun s => ∃ c ∈ bucket v (factor i) true, both (hit c) (three F c) s

def witness : ℕ → ℕ → Family n
  | _, 0 => fun _ _ => False
  | 0, _+1 => fun _ _ => True
  | r+1, t+1 => fun v s =>
    (∃ i, linearBad (witness r t) v i s) ∨ (∃ i, productBad (witness r (t+1)) v i s)
termination_by r _ => r

theorem lin_mono (F : Family n) (v : Fin n) (i : Lin) : Monotone (linearBad F v i) := by
  rintro s t sub ⟨c,hc,h⟩
  exact ⟨c,hc,rising sub h⟩

theorem prod_mono (F : Family n) (v : Fin n) (i : Fin 2) : Monotone (productBad F v i) := by
  rintro s t sub ⟨c,hc,h⟩
  exact ⟨c,hc,rising sub h⟩

theorem witness_mono (r t : ℕ) (v : Fin n) : Monotone (witness r t v) := by
  cases t with
  | zero => rw [witness]; exact monotone_const
  | succ t =>
    cases r with
    | zero => rw [witness]; exact monotone_const
    | succ r =>
      rw [witness]
      rintro s u sub (⟨i,h⟩|⟨i,h⟩)
      · exact Or.inl ⟨i,lin_mono _ _ i sub h⟩
      exact Or.inr ⟨i,prod_mono _ _ i sub h⟩

private theorem union_exp {I : Type} [Fintype I] (hn : 5 ≤ n)
    (E : I → Event (Cell n)) (inc : ∀ i, Monotone (E i))
    {q : ℝ} (h : ∀ i, exp (-q) ≤ 1 - prob (density n) (cells n) (E i)) :
    exp (-(Fintype.card I*q)) ≤ 1-prob (density n) (cells n) (fun s => ∃ i, E i s) := by
  obtain ⟨a,b,_⟩ := density_range hn
  have g := many a b (cells n) Finset.univ E inc _ (exp_pos (-q)).le (fun i _ => h i)
  rw [← mul_neg,exp_nat_mul]
  simpa using g

private theorem linear_bound (hn : 5 ≤ n) (r t : ℕ) (v : Fin n)
    (ih : ∀ w, prob (density n) (cells n) (witness r t w) ≤ failure r t) :
    exp (-(6 * (1-(1-failure r t)^4))) ≤
      1-prob (density n) (cells n) (fun s => ∃ i, linearBad (witness r t) v i s) := by
  obtain ⟨a,b,_⟩ := density_range hn
  obtain ⟨f,g⟩ := failure_range r t
  rw [show (6:ℝ) = Fintype.card Lin by simp [Lin]]
  apply union_exp hn _ (lin_mono _ _)
  intro i
  refine bucket_bound hn v (slot i.1) i.2 (oneChild (witness r t) i) ?_ ?_ ?_ ?_
  · rintro c s u sub ⟨j,h⟩
    exact ⟨j,witness_mono r t _ sub h⟩
  · exact sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr g) (sub_le_self _ f))
  · exact sub_le_self _ (pow_nonneg (sub_nonneg.mpr g) _)
  · intro c
    unfold oneChild
    simpa only [Fintype.card_fin] using all_indices a b (cells n)
      (fun j : Fin 4 => witness r t (c.1 ((slot i.1).succAbove j)))
      (fun _ => witness_mono _ _ _) g (fun _ => ih _)

private theorem product_bound (hn : 5 ≤ n) (r t : ℕ) (v : Fin n)
    (ih : ∀ w, prob (density n) (cells n) (witness r t w) ≤ failure r t) :
    exp (-(2 * failure r t^3)) ≤
      1-prob (density n) (cells n) (fun s => ∃ i, productBad (witness r t) v i s) := by
  obtain ⟨a,b,k⟩ := density_range hn
  obtain ⟨f,g⟩ := failure_range r t
  rw [show (2:ℝ) = Fintype.card (Fin 2) by simp]
  apply union_exp hn _ (prod_mono _ _)
  intro i
  refine bucket_bound hn v (factor i) true (three (witness r t)) (fun _ => rising)
    (pow_nonneg f _) (pow_le_one₀ f g) ?_
  intro c
  have u := bk a b k (cells n) (witness_mono r t (c.1 1)) (witness_mono r t (c.1 2))
  have w := u.trans (mul_le_mul (ih _) (ih _) (Events.range a b _ _).1 f)
  rw [show failure r t ^ 3 = failure r t * (failure r t * failure r t) by ring]
  exact (bk a b k (cells n) (witness_mono r t (c.1 0)) rising).trans
    (mul_le_mul (ih _) w (Events.range a b _ _).1 f)

theorem witness_bound (hn : 5 ≤ n) (r t : ℕ) (v : Fin n) :
    prob (density n) (cells n) (witness r t v) ≤ failure r t := by
  induction r generalizing t v with
  | zero => cases t <;> rw [witness,failure,const] <;> simp [flag]
  | succ r ih =>
    cases t with
    | zero => rw [witness,failure,const]; simp [flag]
    | succ t =>
      obtain ⟨a,b,_⟩ := density_range hn
      rw [witness,failure,sub_eq_add_neg (-(6 * _)),exp_add]
      apply le_sub_comm.mpr
      refine (mul_le_mul (linear_bound hn r t v (ih t)) (product_bound hn r (t+1) v (ih (t+1)))
        (exp_pos _).le (sub_nonneg.mpr (Events.range a b _ _).2)).trans (avoid a b _ ?_ ?_)
      · rintro s u sub ⟨i,h⟩
        exact ⟨i,lin_mono _ _ i sub h⟩
      · rintro s u sub ⟨i,h⟩
        exact ⟨i,prod_mono _ _ i sub h⟩

end GrowingDegree.TriSum.Marked
