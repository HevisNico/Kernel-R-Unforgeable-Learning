module

public import TriSumSignal

/-! Global routing on a labelled tree. The incoming edge of a vertex
specifies its role. Routing through an active product row depends only
on the requested depth and on reserved coins. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.TriSum
open Masks
open scoped Classical

variable {n : ℕ}

inductive Source (n : ℕ) where
  | idle
  | root
  | lin (p : Fin n) (a : Fin 4 → Fin n) (i : Fin 4)
  | prod (p b : Fin n) (a : Fin 3 → Fin n) (i : Fin 3)

structure Plan (n : ℕ) where
  origin : Fin n → Source n
  level : Fin n → ℕ
  order : Fin n → ℕ
  height : ℕ
  start : Fin n
  tree : Seed n → Requests (Fin n)
  reserved : ∀ s t, (∀ i, origin i = .idle → s i = t i) → tree s = tree t
  roots : ∀ j, origin j = .root → j = start ∧ level j = 0
  linear : ∀ j p a i, origin j = .lin p a i →
    j = a i ∧ level j = level p + 1 ∧ order p < order j ∧
    (i.val < 2 → order (a 2) < order j ∧ order (a 3) < order j) ∧
    ∀ s, (tree s).linearRow p a
  product : ∀ j p b a i, origin j = .prod p b a i →
    j = a i ∧ level j = level p + 1 ∧ order p < order j ∧ origin b = .idle ∧
    ∀ s, s b = true → (tree s).activeRow p a

namespace Plan
variable (P : Plan n) {I X : Type}

def pick (s : Seed n) (p b : Fin n) (a : Fin 3 → Fin n) (t : ℕ) : Option (Fin 3) :=
  if s b then some (if h : ∃ i, feasible (P.tree s) (P.height - P.level p - 1) t (a i)
    then h.choose else 0) else none

theorem pick_bit (s : Seed n) (p b : Fin n) (a : Fin 3 → Fin n) (t : ℕ) :
    (P.pick s p b a t).isSome = s b := by
  unfold pick
  split <;> simp_all

def assign (f : Signal I) (s : Seed n) : ℕ → Fin n → Signal I
  | 0, j => match P.origin j with
    | .root => f
    | _ => .fixed false
  | k+1, j => match P.origin j with
    | .idle => .fixed false
    | .root => f
    | .lin p a i => (assign f s k p).linearChild (s (a 2)) (s (a 3)) i
    | .prod p b a i =>
      let u := assign f s k p
      u.productChild (P.pick s p b a u.depth) i

def task (f : Signal I) (s : Seed n) (j : Fin n) := P.assign f s (P.level j) j

variable (f : Signal I) (s : Seed n)
theorem idle {j} (h : P.origin j = .idle) : P.task f s j = .fixed false := by
  unfold task
  cases P.level j <;> simp [assign,h]

theorem root {j} (h : P.origin j = .root) : P.task f s j = f := by
  unfold task
  cases P.level j <;> simp [assign,h]

theorem lin {j p a i} (h : P.origin j = .lin p a i) :
    P.task f s j = (P.task f s p).linearChild (s (a 2)) (s (a 3)) i := by
  unfold task
  rw [(P.linear _ _ _ _ h).2.1,assign,h]

theorem prod {j p b a i} (h : P.origin j = .prod p b a i) :
    P.task f s j = (P.task f s p).productChild
      (P.pick s p b a (P.task f s p).depth) i := by
  unfold task
  rw [(P.product _ _ _ _ _ h).2.1,assign,h]

/-- Every incoming signal depends only on reserved coins and earlier
fresh bits. Product slots are exposed before linear children. -/
theorem causal (t : Seed n) (fixed : ∀ i, P.origin i = .idle → s i = t i)
    (j : Fin n) (prior : ∀ i, P.order i < P.order j → s i = t i) :
    P.task f s j = P.task f t j := by
  induction e : P.order j using Nat.strong_induction_on generalizing j with
  | h r ih =>
    cases h : P.origin j with
    | idle => rw [P.idle f s h,P.idle f t h]
    | root => rw [P.root f s h,P.root f t h]
    | lin p a i =>
      obtain ⟨_,_,lt,earlier,_⟩ := P.linear _ _ _ _ h
      rw [P.lin f s h,P.lin f t h,ih _ (lt.trans_eq e) p (fun k l => prior k (l.trans lt)) rfl]
      by_cases small : i.val < 2
      · rw [prior _ (earlier small).1, prior _ (earlier small).2]
      cases P.task f t p <;> fin_cases i <;> first | rfl | simp at small
    | prod p b a i =>
      obtain ⟨_,_,lt,res,_⟩ := P.product _ _ _ _ _ h
      rw [P.prod f s h,P.prod f t h,ih _ (lt.trans_eq e) p (fun k l => prior k (l.trans lt)) rfl]
      unfold pick
      rw [fixed b res,P.reserved s t fixed]

def encode (v : I → X → Bool) (x : X) (coins : Seed n) : Seed n :=
  fun i => (P.task f coins i).run v x ^^ coins i

theorem injective (v : I → X → Bool) (x : X) : Function.Injective (P.encode f v x) := by
  intro u t eq
  have fix (i) (h : P.origin i = .idle) : u i = t i := by
    have e := congrFun eq i
    simpa [encode,P.idle f u h,P.idle f t h,Signal.run] using e
  funext j
  induction e : P.order j using Nat.strong_induction_on generalizing j with
  | h r ih =>
    have prev (i) (lt : P.order i < P.order j) := ih _ (lt.trans_eq e) i rfl
    have a := congrFun eq j
    simp only [encode,P.causal f u t fix j prev] at a
    exact Bool.xor_right_inj.mp a

def perm (v : I → X → Bool) (x : X) : Equiv.Perm (Seed n) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (P.injective f v x))


theorem lower {T : Requests (Fin n)} (r a b : ℕ) (j : Fin n)
    (le : a ≤ b) (h : feasible T r b j) : feasible T r a j := by
  induction r generalizing a b j with
  | zero => cases a <;> cases b <;> simp_all [feasible]
  | succ r ih =>
    cases a with
    | zero => simp [feasible]
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        simp only [feasible] at h ⊢
        refine ⟨fun u hu i => ih a b _ (by omega) (h.1 u hu i),?_⟩
        intro u hu
        obtain ⟨i,m⟩ := h.2 u hu
        exact ⟨i,ih _ _ _ le m⟩

theorem routed (ok : feasible (P.tree s) P.height f.depth P.start) (j : Fin n) :
    feasible (P.tree s) (P.height - P.level j) (P.task f s j).depth j := by
  induction e : P.level j using Nat.strong_induction_on generalizing j with
  | h r ih =>
    cases h : P.origin j with
    | idle => rw [P.idle f s h]; simp [Signal.depth,feasible]
    | root =>
      obtain ⟨eq,l⟩ := P.roots _ h
      rw [P.root f s h,← e,l,eq,Nat.sub_zero]
      exact ok
    | lin p a i =>
      obtain ⟨eq,l,_,_,child⟩ := P.linear _ _ _ _ h
      have u := ih _ (by omega : P.level p < r) p rfl
      rw [P.lin f s h,← e,l,eq]
      have b := Signal.linear_depth (s (a 2)) (s (a 3)) (P.task f s p) i
      refine lower _ _ _ _ b ?_
      rw [← Nat.sub_sub]
      cases he : (P.task f s p).depth with
      | zero => simp [feasible]
      | succ t =>
        rw [he] at u
        cases hr : P.height - P.level p with
        | zero => rw [hr] at u; simp [feasible] at u
        | succ k =>
          rw [hr,feasible] at u
          exact u.1 a (child s) i
    | prod p b a i =>
      obtain ⟨eq,l,_,_,child⟩ := P.product _ _ _ _ _ h
      have u := ih _ (by omega : P.level p < r) p rfl
      rw [P.prod f s h,← e,l,eq,← Nat.sub_sub]
      generalize ht : P.task f s p = t at u ⊢
      cases t with
      | fixed | leaf => simp [Signal.productChild,Signal.depth,feasible]
      | gate x y z =>
        let t := max x.depth y.depth + 1
        change feasible (P.tree s) _ t p at u
        have good (hb : s b = true) :
            ∃ j, feasible (P.tree s) (P.height-P.level p-1) t (a j) := by
          cases hr : P.height-P.level p with
          | zero => rw [hr] at u; simp [t,feasible] at u
          | succ k =>
            rw [hr] at u
            unfold t at u
            rw [feasible] at u
            exact u.2 a (child s hb)
        simp only [Signal.productChild]
        split
        · next sel =>
            change P.pick s p b a t = some i at sel
            by_cases hb : s b = true
            · have ex := good hb
              simp only [pick,hb,↓reduceIte,ex,Option.some.injEq] at sel
              rw [← sel]
              exact ex.choose_spec
            simp [pick,hb] at sel
        · simp [Signal.depth,feasible]

theorem boundary (ok : feasible (P.tree s) P.height f.depth P.start)
    (j : Fin n) (far : P.height < P.level j) : P.task f s j = .fixed false := by
  have stop (p : Fin n) (l : P.level j = P.level p + 1) : (P.task f s p).depth = 0 := by
    have u := P.routed f s ok p
    rw [Nat.sub_eq_zero_of_le (by omega : P.height ≤ P.level p)] at u
    cases he : (P.task f s p).depth with
    | zero => rfl
    | succ => rw [he] at u; simp [feasible] at u
  cases h : P.origin j with
  | idle => exact P.idle f s h
  | root => have := (P.roots _ h).2; omega
  | lin p a i =>
    have u := stop p (P.linear _ _ _ _ h).2.1
    rw [P.lin f s h]
    cases he : P.task f s p <;> first | rfl | simp [he,Signal.depth] at u
  | prod p b a i =>
    have u := stop p (P.product _ _ _ _ _ h).2.1
    rw [P.prod f s h]
    cases he : P.task f s p <;> first | rfl | simp [he,Signal.depth] at u

end Plan
end GrowingDegree.TriSum
