module

public import AndreevMachineHeader

/-! # Exact binary certificate semantics

Parsing, republishing and comparing rejects malformed public strings.
The number of supplied witness bits must exactly match the number of
coefficient bits. In particular no strings with unused tails are counted.
-/

@[expose] public section
namespace Andreev.Machine.Flat
open BitProgram BitProgram.Forward BitProgram.Gates BitProgram.Verifier

def same (x : Message) (l : Tape) :=
  decide (l.length = x.1) && decide (∀ i < x.1,
    decide (read x.2 i false = read l i false) = true)

theorem same_iff (x l : Tape) : same (raw x) l = true ↔ l = x := by
  change (decide (l.length = x.length) && decide (∀ i < x.length,
    decide (read x i false = read l i false) = true)) = true ↔ _
  rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨len,h⟩
    refine Eq.trans (of_length l false len).symm (Eq.trans ?_ (of_length x false rfl))
    exact congrArg List.ofFn (funext fun i => (h i.val i.isLt).symm)
  · rintro rfl
    exact ⟨rfl,fun _ _ => rfl⟩

open Fast in
theorem fast_same : Fast (fun x : Message × Tape => same x.1 x.2) := by
  have n : Fast (fun x : Message × Tape => x.1.1) := fst.comp fst
  have b : Fast (fun z : (Message × Tape) × ℕ => read z.1.1.2 z.2 false) :=
    (snd.comp (fst.comp fst)).get snd (constBool false)
  have c : Fast (fun z : (Message × Tape) × ℕ => read z.1.2 z.2 false) :=
    (snd.comp fst).get snd (constBool false)
  apply (fast_length_eq snd n).and
  apply n.all (f := fun z => decide (read z.1.1.2 z.2 false = read z.1.2 z.2 false))
  refine (b.pick c c.neg).congr ?_
  intro z
  cases read z.1.1.2 z.2 false <;> cases read z.1.2 z.2 false <;> rfl

def widthOf (z : Output) := Nat.clog 2 z.1

def checks (allow : Output → Bool) (y : Message × Message) :=
  let z := parse y.1
  same y.1 (publish z) && decide (y.2.1 = z.2.1 * widthOf z) &&
    validate allow (z,reshape z.2.1 (widthOf z) y.2.2)

variable {allow : Output → Bool} {z : Output}

open Fast in
theorem fast_checks (h : Fast allow) : Fast (checks allow) := by
  have pub : Fast (fun x : Message × Message => parse x.1) := fast_parse.comp fst
  have t := fst.comp (snd.comp pub)
  have n := width.comp (fst.comp pub)
  exact ((fast_same.comp (fst.pair (fast_publish.comp pub))).and
    ((fst.comp snd).eq (t.mul n))).and ((fast_validate h).comp
      (pub.pair (fast_decode t n (snd.comp snd))))

abbrev Answers (allow : Output → Bool) (x : Tape) :=
  {s : BitProgram.Verifier.Table // publish (parse (raw x)) = x ∧
    validate allow (parse (raw x),s) = true}

def Language (allow : Output → Bool) (x : Tape) := Nonempty (Answers allow x)
noncomputable def Count (allow : Output → Bool) (x : Tape) := Nat.card (Answers allow x)

theorem published (allow : Output → Bool) (hs : shape z.1 z.1 z.2.2 = true) :
    Nonempty (AcceptedTables allow z ≃ Answers allow (publish z)) := by
  refine ⟨Equiv.subtypeEquivRight fun s => ?_⟩
  rw [parse_publish hs]
  simp

theorem checks_iff (x w : Tape) :
    checks allow (raw x,raw w) = true ↔
      let z := parse (raw x)
      publish z = x ∧ w.length = z.2.1 * widthOf z ∧
      validate allow (z,reshape z.2.1 (widthOf z) w) = true := by
  simp only [checks,Bool.and_eq_true,same_iff,decide_eq_true_eq,and_assoc]
  rfl

theorem member (h : Fast allow) : ∃ V : Checker, ∀ x, Nonempty (V.Cert x ≃ Answers allow x) := by
  obtain ⟨V,hV⟩ := checker (fast_checks h) ⟨1,2⟩
  refine ⟨V,fun x => ?_⟩
  let z := parse (raw x)
  let m := z.2.1
  let n := widthOf z
  have spec (w : Tape) : V.Pass x w ↔
      w.length ≤ 1*(x.length+1)^2 ∧ publish z = x ∧ w.length = m*n ∧
      validate allow (z,reshape m n w) = true := by
    rw [hV,checks_iff]
    rfl
  let f : V.Cert x → Answers allow x := fun w =>
    ⟨reshape m n w.val,((spec _).mp w.property).2.1,((spec _).mp w.property).2.2.2⟩
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
  · intro v w eq
    have e : reshape m n v.val = reshape m n w.val := congrArg Subtype.val eq
    exact Subtype.ext ((right ((spec _).mp v.property).2.2.1).symm.trans
      ((congrArg (flatten m n) e).trans (right ((spec _).mp w.property).2.2.1)))
  · rintro ⟨s,hx,hs⟩
    obtain ⟨_,_,_,hi,_,shapeS⟩ := valid hs
    have cap : n ≤ z.1 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    have big : z.1 ≤ x.length := by
      have := congrArg List.length (show publish z = x from hx)
      rw [publish_length] at this
      omega
    have small : m ≤ z.1 := hi
    have back : reshape m n (flatten m n s) = s := left shapeS
    have pass : V.Pass x (flatten m n s) := by
      rw [spec,length,back,one_mul,pow_two]
      exact ⟨Nat.mul_le_mul (by omega) (by omega),hx,rfl,hs⟩
    exact ⟨⟨_,pass⟩,Subtype.ext back⟩

end Andreev.Machine.Flat
