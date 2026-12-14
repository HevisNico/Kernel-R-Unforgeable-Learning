module

public import DisjointEvents
public import CubicFailure
public import Mathlib.Tactic.FieldSimp

/-! Avoidance bounds for unions of dependent increasing events. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.TriSum.Events
open scoped Classical
open Real

variable {α β : Type} {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)

def hit (x : α) : Event α := fun s => x ∈ s

theorem hit_mono (x : α) : Monotone (hit x) := fun _ _ h e => h e

theorem hit_prob (p : ℝ) (x : α) (l : List α) (nd : l.Nodup) :
    prob p l (hit x) = if x ∈ l then p else 0 := by
  induction l with
  | nil => simp [prob,avg,flag,hit]
  | cons y l ih =>
    obtain ⟨ne,d⟩ := List.nodup_cons.mp nd
    rw [cons,ih d]
    by_cases h : x = y
    · subst y
      have u : up x (hit x) = fun _ => True := by funext s; simp [up,hit]
      rw [u,const]
      simp [flag,ne]
    have u : up y (hit x) = hit x := by funext s; simp [up,hit,h]
    rw [u,ih d]
    simp only [List.mem_cons,h,false_or]; ring

include hp hq

theorem avoid (l : List α) {A B : Event α} (ha : Monotone A) (hb : Monotone B) :
    (1-prob p l A)*(1-prob p l B) ≤ 1-prob p l (fun s => A s ∨ B s) := by
  linarith only [add p l A B,harris hp hq l ha hb]

theorem many (l : List α) (S : Finset β) (E : β → Event α)
    (inc : ∀ i, Monotone (E i)) (q : ℝ) (nn : 0 ≤ q)
    (bound : ∀ i ∈ S, q ≤ 1-prob p l (E i)) :
    q^S.card ≤ 1-prob p l (fun s => ∃ i ∈ S, E i s) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty,false_and,exists_false,Finset.card_empty,
      pow_zero,const]; simp [flag]
  | @insert x S hx ih =>
    rw [Finset.card_insert_of_notMem hx,pow_succ']
    have inc' : Monotone (fun s => ∃ i ∈ S, E i s) := by
      rintro s t sub ⟨i,hi,h⟩
      exact ⟨i,hi,inc i sub h⟩
    simp only [Finset.exists_mem_insert]
    exact (mul_le_mul (bound x (Finset.mem_insert_self _ _))
      (ih fun i hi => bound i (Finset.mem_insert_of_mem hi)) (pow_nonneg nn _)
      (sub_nonneg.mpr (range hp hq l _).2)).trans (avoid hp hq l (inc x) inc')

theorem all_indices [Fintype β] (l : List α) (E : β → Event α)
    (inc : ∀ i, Monotone (E i)) {q : ℝ} (le : q ≤ 1)
    (bound : ∀ i, prob p l (E i) ≤ q) :
    prob p l (fun s => ∃ i, E i s) ≤ 1-(1-q)^Fintype.card β := by
  have h := many hp hq l Finset.univ E inc (1-q) (sub_nonneg.mpr le)
    fun i _ => sub_le_sub_left (bound i) _
  simpa using (le_sub_comm.mp h)

omit hp hq in
theorem odds_exp {a q : ℝ} (ha : 0 ≤ a) (hn : 0 ≤ q) (hl : q ≤ 1) :
    exp (-(a*q)) ≤ 1 - a/(1+a)*q := by
  rw [exp_neg]
  have h : 0 < 1+a*q := by positivity
  calc
    _ ≤ (1+a*q)⁻¹ := (inv_le_inv₀ (exp_pos _) h).mpr (by linarith [add_one_le_exp (a*q)])
    _ ≤ _ := by
      field_simp
      nlinarith [mul_nonneg (sq_nonneg a) (mul_nonneg hn (sub_nonneg.mpr hl))]

theorem rows (small : 2*p ≤ 1) (l : List α) (nd : l.Nodup)
    (S : Finset α) (E : α → Event α) (inc : ∀ i, Monotone (E i))
    {a q : ℝ} (ha : 0 ≤ a) (e : p = a/(1+a)) (hn : 0 ≤ q) (hl : q ≤ 1)
    (bound : ∀ i ∈ S, prob p l (E i) ≤ q) :
    exp (-(S.card*a*q)) ≤
      1-prob p l (fun s => ∃ i ∈ S, both (hit i) (E i) s) := by
  rw [show -(S.card*a*q) = (S.card:ℝ)*(-(a*q)) by ring,exp_nat_mul]
  refine many hp hq l S (fun i => both (hit i) (E i)) (fun _ => rising) _ (exp_pos _).le ?_
  intro i hi
  refine (odds_exp ha hn hl).trans (sub_le_sub_left ?_ 1)
  rw [← e]
  refine (bk hp hq small l (hit_mono i) (inc i)).trans ?_
  apply mul_le_mul _ (bound i hi) (range hp hq _ _).1 hp
  rw [hit_prob p i l nd]
  split <;> first | exact hp | exact le_rfl

end GrowingDegree.TriSum.Events
