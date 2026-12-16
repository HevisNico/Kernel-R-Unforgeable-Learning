module

public import AndreevBitVerifier

/-! # Exact table dimensions on untyped input

Use two bounded drops to check a list length. In particular a short
last coefficient or a trailing empty row cannot create another
encoding of an accepted polynomial.
-/

@[expose] public section
namespace Andreev.BitProgram.Verifier

variable {A B : Type} {m n : ℕ}

open Fast in
theorem fast_length_eq [Width A] [Width B] {f : A → List B} {u : A → ℕ}
    (hf : Fast f) (hu : Fast u) : Fast (fun x => decide ((f x).length = u x)) := by
  have high := done.comp (drop.comp (hf.pair hu))
  have low := done.comp (drop.comp (hf.pair (dec.comp hu)))
  refine (high.and (((empty.comp hu).neg.and low).neg)).congr ?_
  intro x
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    List.isEmpty_iff, List.drop_eq_nil_iff, Nat.pred_eq_sub_one, decide_eq_true_eq]
  omega

def shape (m n : ℕ) (s : Table) :=
  decide (s.length = m) && decide (∀ i < m, decide ((read s i []).length = n) = true)

open Fast in
theorem fast_shape [Width A] {f : A → Table} {u v : A → ℕ} (hf : Fast f)
    (hu : Fast u) (hv : Fast v) : Fast (fun x => shape (u x) (v x) (f x)) :=
  (fast_length_eq hf hu).and (hu.all
    (fast_length_eq ((hf.comp fst).get snd nil) (hv.comp fst)))

def write (a : Fin m → Bits n) : Table := List.ofFn fun i => List.ofFn (a i)

theorem write_injective : Function.Injective (write (m := m) (n := n)) := by
  intro a b eq
  have rows := List.ofFn_injective eq
  exact funext fun i => List.ofFn_injective (congrFun rows i)

theorem write_shape (a : Fin m → Bits n) : shape m n (write a) = true := by
  simp only [shape, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨List.length_ofFn,fun i hi => ?_⟩
  unfold write
  have h := read_table (fun j => List.ofFn (a j)) (⟨i,hi⟩ : Fin m) []
  rw [show i = (⟨i,hi⟩ : Fin m).val from rfl,h,List.length_ofFn]

theorem of_length (l : List A) (d : A) (h : l.length = n) :
    (List.ofFn fun i : Fin n => read l i.val d) = l := by
  subst n
  apply List.ext_getElem (by simp)
  intro i _ _
  simp [read]

theorem shape_iff (s : Table) :
    shape m n s = true ↔ ∃ a : Fin m → Bits n, write a = s := by
  constructor
  · intro h
    simp only [shape, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨fun i j => read (read s i.val []) j.val false,?_⟩
    unfold write
    have row (i : Fin m) := of_length (read s i.val []) false (h.2 i.val i.isLt)
    simp_rw [row]
    exact of_length s [] h.1
  · rintro ⟨a,rfl⟩
    exact write_shape a

theorem matrix_shape {p : ℕ} [Fact p.Prime] (Y : Matrix p) :
    shape p p (matrix Y) = true :=
  write_shape (fun i j : Fin p => Y i.val j.val)

theorem matrix_iff {p : ℕ} [Fact p.Prime] (s : Table) :
    shape p p s = true ↔ ∃ Y : Matrix p, matrix Y = s := by
  constructor
  · intro h
    obtain ⟨a,rfl⟩ := (shape_iff s).mp h
    refine ⟨fun x y => a ⟨x.val,x.val_lt⟩ ⟨y.val,y.val_lt⟩,?_⟩
    unfold matrix write
    congr 1
    funext i
    congr 1
    funext j
    simp [ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt]
  · rintro ⟨Y,rfl⟩
    exact matrix_shape Y

end Andreev.BitProgram.Verifier
