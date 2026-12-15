module

public import TimeSampling
public import ProbeLeaves

/-! A layered branching program at fixed tape. Each step reads one symbol.
The clock is free and the state set bounds the width. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time
open scoped Classical
variable {I A Q : Type} [DecidableEq I] [Fintype I] {r B H : ℕ}

structure Program (I A Q : Type) where
  start : Q
  query : ℕ → Q → I
  step : ℕ → Q → A → Q

inductive Plan (I A Q : Type) where
  | done (q : Q)
  | ask (i : I) (next : A → Plan I A Q)

namespace Plan
def play : Plan I A Q → (I → A) → Q
  | .done q, _ => q
  | .ask i next, x => (next (x i)).play x

def seen : Plan I A Q → (I → A) → Finset I
  | .done _, _ => ∅
  | .ask i next, x => insert i ((next (x i)).seen x)

def plug : Plan I A Q → (Q → Finset I → Tree I A) → Tree I A
  | .done q, k => k q ∅
  | .ask i next, k => .ask i fun a => (next a).plug fun q S => k q (insert i S)

omit [Fintype I] in
theorem run_plug (p : Plan I A Q) (x : I → A) (k : Q → Finset I → Tree I A) :
    (p.plug k).run x = (k (p.play x) (p.seen x)).run x := by
  induction p generalizing k with
  | done => rfl
  | ask i next ih => simp only [plug,Tree.run,play,seen,ih]

theorem free_plug (p : Plan I A Q) (x : I → A) (k : Q → Finset I → Tree I A) (i : I) :
    i ∈ (p.plug k).unread x ↔ i ∉ p.seen x ∧ i ∈ (k (p.play x) (p.seen x)).unread x := by
  induction p generalizing k with
  | done => simp [plug,seen,play]
  | ask j next ih =>
    simp only [plug,Tree.unread,play,seen,Finset.mem_erase,Finset.mem_insert,ih]
    tauto
end Plan

namespace Program
variable (P : Program I A Q)

def state (x : I → A) : ℕ → Q
  | 0 => P.start
  | t+1 => P.step t (state x t) (x (P.query t (state x t)))

def chunk : ℕ → ℕ → Q → Plan I A Q
  | 0, _, q => .done q
  | l+1, t, q => .ask (P.query t q) fun a => chunk l (t+1) (P.step t q a)

omit [DecidableEq I] [Fintype I] in
theorem execute (x : I → A) (l t : ℕ) :
    (P.chunk l t (P.state x t)).play x = P.state x (t+l) := by
  induction l generalizing t with
  | zero => rfl
  | succ l ih =>
    rw [chunk,Plan.play,← state,ih,show t+1+l = t+(l+1) by omega]

omit [Fintype I] in
theorem cap (x : I → A) (l t : ℕ) (q : Q) : ((P.chunk l t q).seen x).card ≤ l := by
  induction l generalizing t q with
  | zero => simp [chunk,Plan.seen]
  | succ l ih =>
    rw [chunk,Plan.seen]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (ih _ _))

def path (B : ℕ) (x : I → A) (j : Fin r) :=
  (P.chunk B (j.val*B) (P.state x (j.val*B))).seen x

abbrev Record (Q : Type) (r H : ℕ) := Fin r → Q × (Fin H → Bool) × (Fin H → Bool)

def tag (i l : Fin H → I) (q : Q) (S : Finset I) :=
  (q,fun a => decide (i a ∈ S),fun a => decide (l a ∈ S))

def actual (B : ℕ) (i l : Fin H → I) (x : I → A) (j : Fin r) :=
  tag i l (P.state x ((j.val+1)*B)) (P.path B x j)

def before (g : Record Q r H) (t : ℕ) :=
  if h : 0 < t ∧ t ≤ r then (g ⟨t-1,by omega⟩).1 else P.start

def proposed (B : ℕ) (g : Record Q r H) (j : Fin r) :=
  P.chunk B (j.val*B) (P.before g j.val)

omit [Fintype I] in
theorem before_actual (B : ℕ) (i l : Fin H → I) (x : I → A) (t : ℕ) (h : t ≤ r) :
    P.before (r := r) (P.actual B i l x) t = P.state x (t*B) := by
  cases t with
  | zero => simp [before,state]
  | succ t => simp [before,h,actual,tag]

omit [Fintype I] in
theorem certify (i l : Fin H → I) (x : I → A) (g : Record Q r H) (B : ℕ)
    (check : ∀ j, tag i l ((P.proposed B g j).play x) ((P.proposed B g j).seen x) = g j) :
    g = P.actual B i l x := by
  have eq (t : ℕ) (h : t ≤ r) : P.before g t = P.state x (t*B) := by
    induction t with
    | zero => simp [before,state]
    | succ t ih =>
      have e := congrArg Prod.fst (check ⟨t,h⟩)
      simp only [tag,proposed,ih (by omega),execute,← Nat.succ_mul] at e
      simpa [before,h] using e.symm
  funext j
  rw [← check j,proposed,eq _ j.isLt.le,execute,← Nat.succ_mul]
  rfl

end Program
end ProbeBounds.Time
