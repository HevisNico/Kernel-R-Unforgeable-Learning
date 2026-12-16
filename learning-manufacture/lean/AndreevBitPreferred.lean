module

public import AndreevBitScan

/-! # The single-pass preference for the first cubic class -/

@[expose] public section
namespace Andreev.BitProgram.Mask
open Families

variable {A : Type}

def visit (p n : A → ℕ) (f : Test A) (prefer : A × ℕ → Bool) (x : A) (s : Bits) (i : ℕ) :=
  let k := card (p x) s
  let c := add (p x) s i
  if decide (k < n x) && prefer (x,i) && f (x,k+1,c) then c else s

def once (p n : A → ℕ) (f : Test A) (prefer : A × ℕ → Bool) (x : A) (i : ℕ) :=
  (List.range i).foldl (visit p n f prefer x) []

def preferred (p n : A → ℕ) (f : Test A) (prefer : A × ℕ → Bool) (x : A) :=
  let s := once p n f prefer x (p x)
  if card (p x) s = n x then s else run p f x (n x)

variable [Width A] {p n : A → ℕ} {f : Test A} {prefer : A × ℕ → Bool}

open Fast in
theorem fast_visit (hp : Fast p) (hn : Fast n) (hf : Fast f) (hr : Fast prefer) :
    Fast (fun x : A × ℕ × Bits => visit p n f prefer x.1 x.2.2 x.2.1) := by
  have x : Fast (fun x : A × ℕ × Bits => x.1) := fst
  have i : Fast (fun x : A × ℕ × Bits => x.2.1) := fst.comp snd
  have s : Fast (fun x : A × ℕ × Bits => x.2.2) := snd.comp snd
  have a := (hp.comp x).pair s
  have k := fast_card.comp a
  have c := fast_add.comp (a.pair i)
  have ok := ((k.lt (hn.comp x)).and (hr.comp (x.pair i))).and
    (hf.comp (x.pair ((inc.comp k).pair c)))
  exact ok.pick c s

omit [Width A] in
theorem once_step (x : A) (i : ℕ) :
    once p n f prefer x (i+1) = visit p n f prefer x (once p n f prefer x i) i := by
  simp [once, List.range_succ]

theorem fast_once (hp : Fast p) (hn : Fast n) (hf : Fast f) (hr : Fast prefer) :
    Fast (fun x => once p n f prefer x (p x)) := by
  obtain ⟨_,q,_,poly,le⟩ := id hp
  refine Fast.iterate hp .nil (fast_visit hp hn hf hr) (once p n f prefer)
    (fun _ => rfl) (fun _ _ _ => (once_step _ _).symm) ((poly.scale 2).add (.const 1)) ?_
  intro x m h i _
  have := (le _ _ h).2
  rw [nat_bits] at this
  induction i with
  | zero => change bits ([] : Bits) ≤ _; rw [nil_bits]; omega
  | succ i ih =>
    rw [once_step, visit]
    split
    · exact (add_size _ _ _).trans (by omega)
    · exact ih (by omega)

theorem fast_preferred (hp : Fast p) (hn : Fast n) (hf : Fast f) (hr : Fast prefer) :
    Fast (preferred p n f prefer) := by
  have s := fast_once hp hn hf hr
  exact ((fast_card.comp (hp.pair s)).eq hn).cond s (fast_run hp hf hn)

variable {q : ℕ} [NeZero q] (x : A) (t : ℕ → Finset (ZMod q) → Bool × ℕ)
    (r : ZMod q → Bool) (eq : p x = q) (checks : Checks f x t)
    (pref : ∀ a : ZMod q, prefer (x,a.val) = r a)

include eq checks pref

omit [Width A] in
theorem visit_spec (l : List ℕ) (hle : ∀ i ∈ l, i < q)
    {s : Bits} {S : Finset (ZMod q)} (h : Models s S) :
    Models (l.foldl (visit p n f prefer x) s)
      (Scan.once r t (n x) (l.map fun i : ℕ => (i : ZMod q)) S).1 := by
  induction l generalizing s S with
  | nil => exact h
  | cons i l ih =>
    have lt := hle i List.mem_cons_self
    have e : (i : ZMod q).val = i := (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt lt)
    have added := h.added (i : ZMod q)
    rw [e] at added
    have good := pref (i : ZMod q)
    rw [e] at good
    have tail : ∀ j ∈ l, j < q := fun _ hm => hle _ (List.mem_cons_of_mem _ hm)
    rw [List.foldl_cons, List.map_cons, Scan.once]
    simp only [visit, eq, h.size, good, checks _ added, Bool.and_eq_true, decide_eq_true_eq]
    by_cases small : S.card < n x
    · cases r (i : ZMod q) <;> cases h₂ : (t (S.card+1) (insert (i : ZMod q) S)).1 <;>
        simp [small, h₂] <;> first | exact ih tail h | exact ih tail added
    · have done (l : List ℕ) :
          l.foldl (visit p n f prefer x) s = s := by
        induction l with
        | nil => rfl
        | cons i l il =>
          rw [List.foldl_cons, show visit p n f prefer x s i = s by
            simp [visit, eq, h.size, small], il]
      simpa [small, done] using h

omit [Width A] in
theorem preferred_spec :
    Models (preferred p n f prefer x)
      (Scan.preferred r t (n x) (Tableau.elems q)).1 := by
  have pass := visit_spec (n := n) x t r eq checks pref (List.range q) (fun _ h => List.mem_range.mp h) empty
  rw [← Enum.elems] at pass
  have initial : Models (once p n f prefer x (p x))
      (Scan.once r t (n x) (Tableau.elems q) ∅).1 := by
    rw [eq]
    exact pass
  unfold preferred Scan.preferred
  dsimp only
  have size : card (p x) (once p n f prefer x (p x)) =
      (Scan.once r t (n x) (Tableau.elems q) ∅).1.card := (congrArg (fun m => card m
        (once p n f prefer x (p x))) eq).trans initial.size
  rw [size]
  split
  · exact initial
  · exact run_spec x t eq checks _

end Andreev.BitProgram.Mask
