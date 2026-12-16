module

public import AndreevMachine

/-! # Finite control for sequence, choice and repetition

The labels of a compound machine form a finite disjoint union.
All tests and loop back-edges are included in the running times.
-/

@[expose] public section
namespace Andreev.Machine.Program

def act (op : View → Ops) : Program where
  Q := Unit
  entry := ()
  next _ v := (none, op v)

def seq (P R : Program) : Program where
  Q := P.Q ⊕ R.Q
  entry := .inl P.entry
  next q v := match q with
    | .inl p =>
      let u := P.next p v
      (some (u.1.elim (.inr R.entry) Sum.inl),u.2)
    | .inr r =>
      let u := R.next r v
      (u.1.map Sum.inr,u.2)

def test (b : View → Bool) (P R : Program) : Program where
  Q := Option (P.Q ⊕ R.Q)
  entry := none
  next q v := match q with
    | none => (some (some (if b v then .inl P.entry else .inr R.entry)),idle)
    | some (.inl p) =>
      let u := P.next p v
      (u.1.map (some ∘ Sum.inl),u.2)
    | some (.inr r) =>
      let u := R.next r v
      (u.1.map (some ∘ Sum.inr),u.2)

def repeatWhile (b : View → Bool) (P : Program) : Program where
  Q := Option P.Q
  entry := none
  next q v := match q with
    | none => (if b v then some (some P.entry) else none,idle)
    | some p =>
      let u := P.next p v
      (some u.1,u.2)

variable {P R : Program} {s t u : Store} {n m : ℕ} {b : View → Bool}

theorem runAct (op : View → Ops) (s : Store) :
    (act op).Runs s (apply (op (view s)) s) 1 :=
  .step (.refl _ _)

theorem Runs.seq (h : P.Runs s t n) (g : R.Runs t u m) :
    (P.seq R).Runs s u (n+m) := by
  let f : Option P.Q → Option (P.seq R).Q :=
    fun p => some (p.elim (Sum.inr R.entry) Sum.inl)
  let r : Option R.Q → Option (P.seq R).Q := Option.map Sum.inr
  have a := Steps.lift (R := P.seq R) h f (fun q _ => ⟨Sum.inl q,rfl,rfl⟩)
  have c := Steps.lift (R := P.seq R) g r (fun q _ => ⟨Sum.inr q,rfl,rfl⟩)
  exact a.trans c

theorem Runs.yes (h : P.Runs s t n) (hb : b (view s) = true) :
    (test b P R).Runs s t (n+1) := by
  let f : Option P.Q → Option (test b P R).Q := Option.map (some ∘ Sum.inl)
  apply Steps.step
  have eq : (test b P R).advance (test b P R).entry s = (f (some P.entry),s) := by
    simp only [advance,test,hb,↓reduceIte]
    rfl
  rw [eq]
  exact Steps.lift (R := test b P R) h f (fun q _ => ⟨some (.inl q),rfl,rfl⟩)

theorem Runs.no (h : R.Runs s t n) (hb : b (view s) = false) :
    (test b P R).Runs s t (n+1) := by
  let f : Option R.Q → Option (test b P R).Q := Option.map (some ∘ Sum.inr)
  apply Steps.step
  have eq : (test b P R).advance (test b P R).entry s = (f (some R.entry),s) := by
    simp only [advance,test,hb,Bool.false_eq_true,↓reduceIte]
    rfl
  rw [eq]
  exact Steps.lift (R := test b P R) h f (fun q _ => ⟨some (.inr q),rfl,rfl⟩)

theorem stop (hb : b (view s) = false) : (repeatWhile b P).Runs s s 1 := by
  apply Steps.step
  have eq : (repeatWhile b P).advance (repeatWhile b P).entry s = (none,s) := by
    simp only [advance,repeatWhile,hb,Bool.false_eq_true,↓reduceIte]
    rfl
  rw [eq]
  exact .refl _ _

theorem Runs.more (h : P.Runs s t n) (g : (repeatWhile b P).Runs t u m)
    (hb : b (view s) = true) : (repeatWhile b P).Runs s u (n+m+1) := by
  apply Steps.step
  let f : Option P.Q → Option (repeatWhile b P).Q := some
  have eq : (repeatWhile b P).advance (repeatWhile b P).entry s =
      (f (some P.entry),s) := by
    simp only [advance,repeatWhile,hb,↓reduceIte]
    rfl
  rw [eq]
  exact (Steps.lift (R := repeatWhile b P) h f (fun q _ => ⟨some q,rfl,rfl⟩)).trans g

theorem Runs.seqMore (h : P.Runs s t n) (g : ((repeatWhile b P).seq R).Runs t u m)
    (hb : b (view s) = true) : ((repeatWhile b P).seq R).Runs s u (n+m+1) := by
  let M := (repeatWhile b P).seq R
  let f : Option P.Q → Option M.Q := fun q => some (.inl q)
  have eq : M.advance M.entry s = (f (some P.entry),s) := by
    simp only [M,advance,Program.seq,repeatWhile,hb,↓reduceIte]
    rfl
  change M.Runs _ _ _
  apply Steps.step
  rw [eq]
  exact (Steps.lift (R := M) h f (fun q _ => ⟨.inl (some q),rfl,rfl⟩)).trans g

end Andreev.Machine.Program
