module

public import TimeBlocks

/-! A colour verifier checks both visits and exits, then rejects paths
with too few unread positions. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Program
open scoped Classical
variable {I A Q : Type} [DecidableEq I] [Fintype I] {r B H : ℕ}
variable (P : Program I A Q) (B m : ℕ) (i l : Fin H → I) (g : Record Q r H)

def scan : List (Fin r) → Finset I → Tree I A
  | [], U => .leaf (if m ≤ U.card then 1 else 0)
  | j::js, U => (P.proposed B g j).plug fun q S =>
    if tag i l q S = g j then scan js (U \ S) else .leaf 0

def checks (x : I → A) (j : Fin r) :=
  tag i l ((P.proposed B g j).play x) ((P.proposed B g j).seen x) = g j

def rest (x : I → A) (js : List (Fin r)) (U : Finset I) :=
  U.filter fun t => ∀ j ∈ js, t ∉ (P.proposed B g j).seen x

omit [Fintype I] in
theorem rest_cons (x : I → A) (j : Fin r) (js : List (Fin r)) (U : Finset I) :
    P.rest B g x (j::js) U = P.rest B g x js (U \ (P.proposed B g j).seen x) := by
  ext t
  simp [rest,and_assoc]

omit [Fintype I] in
theorem run_scan (x : I → A) (js : List (Fin r)) (U : Finset I) :
    (P.scan B m i l g js U).run x =
      if (∀ j ∈ js, P.checks B i l g x j) ∧ m ≤ (P.rest B g x js U).card then 1 else 0 := by
  induction js generalizing U with
  | nil => simp [scan,rest,Tree.run]
  | cons j js ih =>
    rw [scan,Plan.run_plug,rest_cons]
    by_cases h : P.checks B i l g x j
    · rw [ite_eq_left (show tag i l _ _ = g j from h),ih]
      simp only [List.forall_mem_cons,h,true_and]
    simp [checks] at h
    simp [checks,h,Tree.run]

theorem free_scan (x : I → A) (js : List (Fin r)) (U : Finset I)
    (test : ∀ j ∈ js, P.checks B i l g x j) :
    P.rest B g x js U ⊆ (P.scan B m i l g js U).unread x := by
  induction js generalizing U with
  | nil => simp [scan,Tree.unread]
  | cons j js ih =>
    rw [rest_cons,scan]
    intro t ht
    rw [Plan.free_plug]
    refine ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp ht).1).2,?_⟩
    rw [ite_eq_left (show tag i l _ _ = g j from test j (by simp))]
    exact ih _ (fun k h => test k (by simp [h])) ht

def indices (c : Fin r → Bool) (b : Bool) :=
  (Finset.univ.filter fun j => c j = b).toList

def verifier (c : Fin r → Bool) (b : Bool) :=
  P.scan B m i l g (indices c b) Finset.univ

theorem bounded (c : Fin r → Bool) (b : Bool) : (P.verifier B m i l g c b).bounded := by
  intro x
  rw [verifier,run_scan]
  split <;> simp

theorem misses (c : Fin r → Bool) (b : Bool) : (P.verifier B m i l g c b).misses m := by
  intro x h
  rw [verifier,run_scan] at h
  split at h
  next v => exact v.2.trans (Finset.card_le_card (P.free_scan B m i l g x _ _ v.1))
  contradiction

theorem actual_rest (x : I → A) (c : Fin r → Bool) (b : Bool) :
    P.rest B (P.actual B i l x) x (indices c b) Finset.univ =
      missed (P.path B x) (!b) c := by
  ext t
  simp only [rest,indices,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_toList,
    proposed,before_actual _ _ _ _ _ _ (Fin.isLt _).le,missed,mono,visits]
  simp only [path]
  constructor
  · intro h j hj
    have ne : c j ≠ b := fun e => h j e hj
    cases b <;> cases u : c j <;> simp_all
  rintro h j e hj
  have a := h j hj
  simp [e] at a

theorem verify (x : I → A) (c : Fin r → Bool) :
    (P.verifier B m i l g c true).run x * (P.verifier B m i l g c false).run x =
    if g = P.actual B i l x ∧ keep (P.path B x) m c then 1 else 0 := by
  simp only [verifier,run_scan]
  by_cases eq : g = P.actual B i l x
  · subst g
    have all (j : Fin r) : P.checks B i l (P.actual B i l x) x j := by
      rw [checks,proposed,before_actual _ _ _ _ _ _ j.isLt.le,execute,← Nat.succ_mul]
      rfl
    simp only [all,implies_true,true_and,actual_rest,Bool.not_true,Bool.not_false,
      keep,eq_self]
    split_ifs <;> simp_all
  simp only [eq,false_and,ite_false]
  split_ifs with a b <;> try simp
  apply False.elim
  apply eq
  apply P.certify i l x g B
  intro j
  cases h : c j
  · exact b.1 j (by simp [indices,h])
  exact a.1 j (by simp [indices,h])

end ProbeBounds.Time.Program
