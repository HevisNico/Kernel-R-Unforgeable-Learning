module

public import MarkedFailure
public import SampleCost
public import TriSumFibre

/-! Return to the independent-list model. The same exceptional budget
controls all roots. Hosts with repeated rows already fail peeling. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.TriSum.Marked
open Events
open scoped Classical BigOperators

variable {n m : ℕ}

def paint (H : Host n m) (b : Seed m) : Fin m → Cell n := fun i => (H i,b i)

def cost (H : Host n m) (r t : ℕ) :=
  𝔼 b : Seed m, flag (Function.Injective H ∧ ∃ v, witness r t v (sample (paint H b)))

theorem cost_nn (H : Host n m) (r t : ℕ) : 0 ≤ cost H r t :=
  Finset.expect_nonneg fun _ _ => flag_nonneg _

theorem paint_law (f : (Fin m → Cell n) → ℝ) :
    (𝔼 H : Host n m, 𝔼 b : Seed m, f (paint H b)) = 𝔼 g, f g := by
  let e : (Host n m × Seed m) ≃ (Fin m → Cell n) :=
    ⟨fun z => paint z.1 z.2,fun g => (fun i => (g i).1,fun i => (g i).2),
      fun _ => rfl,fun _ => rfl⟩
  have h := Fintype.expect_equiv e (fun z => f (paint z.1 z.2)) f (fun _ => rfl)
  rwa [← Finset.univ_product_univ,Finset.expect_product] at h

theorem cost_bound (hn : 5 ≤ n) (r t : ℕ) :
    (𝔼 H : Host n (2*n), cost H r t) ≤ 6*(n:ℝ)^2*failure r t := by
  let A : Event (Cell n) := fun s => ∃ v, witness r t v s
  have eq : Fintype.card (Cell n) * odds n = (↑(2*n : ℕ):ℝ) := by
    have pos : 0 < (Fintype.card (Row n) : ℝ) := by
      exact_mod_cast (show 0 < Fintype.card (Row n) by have := enough hn; omega)
    rw [Fintype.card_prod,Fintype.card_bool,odds]
    push_cast
    field_simp
  have h := Events.comparison (by omega : 1 ≤ 2*n) A (by unfold odds; positivity) eq
  rw [← paint_law] at h
  have u : (𝔼 H : Host n (2*n), cost H r t) ≤
      3 * (↑(2*n : ℕ):ℝ) * prob (density n) (cells n) A := by
    refine le_trans (Finset.expect_le_expect ?_) h
    intro H _
    refine Finset.expect_le_expect ?_
    intro b _
    by_cases v : Function.Injective H
    · have inj : Function.Injective (paint H b) :=
        fun _ _ e => v (congrArg Prod.fst e)
      simp [v,inj,A,flag]
    simp only [flag,v,false_and,↓reduceIte]
    split <;> norm_num
  have w : prob (density n) (cells n) A ≤ n * failure r t := by
    have aux (l : List (Fin n)) :
        prob (density n) (cells n) (fun s => ∃ v ∈ l, witness r t v s) ≤
          l.length * failure r t := by
      induction l with
      | nil => simp [Events.const,flag]
      | cons x l ih =>
        simp only [List.mem_cons,exists_eq_or_imp,List.length_cons,Nat.cast_add,Nat.cast_one]
        obtain ⟨a,b,_⟩ := density_range hn
        let B : Event (Cell n) := fun s => ∃ v ∈ l, witness r t v s
        have g := Events.add (density n) (cells n) (witness r t x) B
        have nn := (Events.range a b (cells n) (fun s => witness r t x s ∧ B s)).1
        unfold B at g nn
        linarith only [g,nn,ih,witness_bound hn r t x]
    simpa [A] using aux (Finset.univ : Finset (Fin n)).toList
  refine u.trans ((mul_le_mul_of_nonneg_left w (by positivity)).trans_eq ?_)
  push_cast; ring

theorem no_repeat {H : Host n m} {k : ℕ} (clear : Clear H k) (hk : 2 ≤ k) :
    Function.Injective H := by
  intro i j e
  by_contra ne
  let S : Finset (Fin m) := {i,j}
  have size : S.card = 2 := by simp [S,ne]
  refine clear S size.ge (size.le.trans hk) ?_
  have sub : Finset.univ.image (labels (fun z : S => H z)) ⊆ Finset.univ.image (H j) := by
    intro x hx
    obtain ⟨⟨⟨a,ha⟩,b⟩,_,rfl⟩ := Finset.mem_image.mp hx
    have eq : H a = H j := by
      simp only [S,Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl <;> first | exact e | rfl
    exact Finset.mem_image.mpr ⟨b,Finset.mem_univ _,congrArg (fun w : Row n => w b) eq.symm⟩
  refine (Finset.card_le_card sub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ,Fintype.card_fin,Fintype.card_coe,size]
  decide

end GrowingDegree.TriSum.Marked
