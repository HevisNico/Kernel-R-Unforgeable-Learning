module

public import AndreevMachineCell

/-! # Local constraints determine the complete computation

A blank on the initial witness stack forces every subsequent position
to be blank. This gives a unique certificate even when its length is
strictly smaller than the machine's bound.
-/

@[expose] public section
namespace Andreev.Machine.Grid
open Program

abbrev Trace (P : Program) := ℕ → ℕ → Cell P

def history (V : Checker) (x w : Tape) : Trace V.machine :=
  fun t => cell V.machine (V.machine.run x w t)

def initial (P : Program) (a : Cell P) (r : View) (bit : Option Bool) (free : Bool) :=
  a.1 = some P.entry ∧ a.2 = ⟨a.2.a,none,none,bit,none⟩ ∧
  (free = false → a.2.a = none) ∧ (a.2.a = none → r.a = none)

def accepted (P : Program) (h : Cell P) := h.1 = none ∧ h.2.a = some true

def neighbor (V : Checker) (n i : ℕ) (r : Cell V.machine) :=
  if i+1 < depth V n then r.2 else blank

def Local (V : Checker) (n : ℕ) (x : Tape) (a : Trace V.machine) (t i : ℕ) :=
  let r := neighbor V n i (a t (i+1))
  (t = 0 → initial V.machine (a t i) r x[i]? (decide (i < V.limit.atSize n))) ∧
    (t < V.time.atSize n → a (t+1) i =
      step V.machine (decide (i = 0)) (a t 0) (a t (i-1)).2 (a t i).2 r) ∧
    (t = V.time.atSize n → accepted V.machine (a t 0))

def Valid (V : Checker) (x : Tape) (a : Trace V.machine) :=
  ∀ t ≤ V.time.atSize x.length, ∀ i < depth V x.length, Local V x.length x a t i

theorem recover (k : ℕ) (f : ℕ → Option Bool) (endAt : f k = none)
    (chain : ∀ i, i < k → f i = none → f (i+1) = none) :
    ∃ w : Tape, w.length ≤ k ∧ ∀ i ≤ k, w[i]? = f i := by
  have terminal : ∃ i, f i = none := ⟨_,endAt⟩
  let l := Nat.find terminal
  let w := List.ofFn fun i : Fin l => (f i.val).getD false
  refine ⟨w,by rw [show w.length = l from List.length_ofFn]; exact Nat.find_min' terminal endAt,?_⟩
  intro i hi
  unfold w
  rw [List.getElem?_ofFn]
  split
  · next h =>
      have e : f i ≠ none := Nat.find_min terminal h
      cases eq : f i with
      | none => exact (e eq).elim
      | some b => rfl
  · next h =>
      symm
      have le : l ≤ i := Nat.le_of_not_gt h
      clear h
      induction i, le using Nat.le_induction with
      | base => exact Nat.find_spec terminal
      | succ i _ ih => exact chain i hi (ih (by omega))

variable {V : Checker} {x w : Tape} {a : Trace V.machine}

theorem depth_pos (V : Checker) (n : ℕ) : 0 < depth V n := Nat.succ_pos _

theorem cover (V : Checker) (n : ℕ) : V.limit.atSize n < depth V n := by unfold depth; omega

theorem right_eq (hw : w.length ≤ V.limit.atSize x.length) {t : ℕ}
    (ht : t ≤ V.time.atSize x.length) (i : ℕ) :
    neighbor V x.length i (history V x w t (i+1)) = row (V.machine.run x w t).2 (i+1) := by
  unfold neighbor
  split
  · rfl
  · next h => exact (outside V x w hw ht (Nat.le_of_not_gt h)).symm

theorem final_iff (V : Checker) (x w : Tape) :
    V.Pass x w ↔ w.length ≤ V.limit.atSize x.length ∧
      accepted V.machine (history V x w (V.time.atSize x.length) 0) := by
  simp only [Checker.Pass,history,cell,accepted,top,view]

theorem correct (pass : V.Pass x w) : Valid V x (history V x w) := by
  intro t ht i _
  obtain ⟨hw,ok⟩ := (final_iff _ _ _).mp pass
  unfold Local
  rw [right_eq hw ht]
  refine ⟨?_,fun _ => ?_,fun eq => eq.symm ▸ ok⟩
  · rintro rfl
    change initial _ (some V.machine.entry,row (start x w) i)
      (row (start x w) (i+1)) _ _
    simp only [initial,row,start,List.getElem?_nil,List.getElem?_eq_none_iff,
      decide_eq_false_iff_not]
    exact ⟨trivial,trivial,fun h => by omega,fun h => by omega⟩
  · unfold history
    rw [run_succ]
    exact (step_eq _ _ _).symm

theorem Valid.source (h : Valid V x a) :
    ∃ w : Tape, w.length ≤ V.limit.atSize x.length ∧
      ∀ i < depth V x.length, a 0 i = history V x w 0 i := by
  let k := V.limit.atSize x.length
  have lt : k < depth V x.length := cover _ _
  have init (i : ℕ) (hi : i < depth V x.length) := (h 0 (Nat.zero_le _) i hi).1 rfl
  have nil (i : ℕ) (hi : i < depth V x.length) (hk : k ≤ i) : (a 0 i).2.a = none :=
    (init i hi).2.2.1 (decide_eq_false (Nat.not_lt.mpr hk))
  have chain (i : ℕ) (hi : i < k) (e : (a 0 i).2.a = none) : (a 0 (i+1)).2.a = none := by
    have := (init i (by omega)).2.2.2 e
    simpa only [neighbor,show i+1 < depth V x.length from by omega,↓reduceIte] using this
  obtain ⟨w,hw,eq⟩ := recover k (fun i => (a 0 i).2.a) (nil k lt le_rfl) chain
  refine ⟨w,hw,fun i hi => ?_⟩
  have same : w[i]? = (a 0 i).2.a := by
    by_cases small : i ≤ k
    · exact eq i small
    · rw [nil i hi (by omega),List.getElem?_eq_none (by omega)]
  have first := init i hi
  change a 0 i = (some V.machine.entry,row (start x w) i)
  apply Prod.ext first.1
  simpa only [row,start,List.getElem?_nil,same] using first.2.1

def Agree (V : Checker) (n : ℕ) (a b : Trace V.machine) :=
  ∀ t ≤ V.time.atSize n, ∀ i < depth V n, a t i = b t i

theorem near {b : Trace V.machine} {n t i : ℕ}
    (eq : ∀ j < depth V n, a t j = b t j) :
    neighbor V n i (a t (i+1)) = neighbor V n i (b t (i+1)) := by
  unfold neighbor
  split
  · next h => rw [eq _ h]
  · rfl

theorem Valid.transfer {b : Trace V.machine} (h : Valid V x a)
    (e : Agree V x.length b a) : Valid V x b := by
  intro t ht i hi
  have g := h t ht i hi
  have f := e t ht
  unfold Local at g ⊢
  rw [near f,f _ hi,f _ (depth_pos _ _),f _ (by omega : i-1 < depth V x.length)]
  exact ⟨g.1,fun lt => (e _ lt i hi).trans (g.2.1 lt),g.2.2⟩

theorem Valid.unique (h : Valid V x a) :
    ∃ w : V.Cert x, Agree V x.length a (history V x w.val) := by
  obtain ⟨w,hw,init⟩ := h.source
  have e : Agree V x.length a (history V x w) := by
    intro t ht
    induction t with
    | zero => exact init
    | succ t ih =>
      intro i hi
      have prev := ih (by omega)
      have cur := (h t (by omega) i hi).2.1 ht
      rw [cur,near prev,right_eq hw (by omega),prev _ (depth_pos _ _),prev _ hi,
        prev _ (by omega : i-1 < depth V x.length)]
      unfold history
      rw [run_succ]
      exact step_eq _ _ _
  have final := (h _ le_rfl _ (depth_pos _ _)).2.2 rfl
  rw [e _ le_rfl _ (depth_pos _ _)] at final
  exact ⟨⟨w,(final_iff _ _ _).mpr ⟨hw,final⟩⟩,e⟩

theorem distinguish {u v : V.Cert x}
    (h : Agree V x.length (history V x u.val) (history V x v.val)) : u = v := by
  apply Subtype.ext
  apply List.ext_getElem?
  intro i
  by_cases hi : i < depth V x.length
  · exact congrArg (fun c : Cell V.machine => c.2.a) (h 0 (Nat.zero_le _) i hi)
  · have := cover V x.length
    have hu := u.property.1
    have hv := v.property.1
    rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

end Andreev.Machine.Grid
