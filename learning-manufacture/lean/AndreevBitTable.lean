module

public import AndreevBitArithmetic

/-! # Sequential tables in the bit program model

Read by successive pops. Build a table from the last index to zero.
Both copying and the sizes of all intermediate lists are accounted for.
-/

@[expose] public section
namespace Andreev.BitProgram
open Families

variable {A B : Type} [Width A] [Width B]

theorem drop_bits (xs : List B) (i : ℕ) : bits (xs.drop i) ≤ bits xs := by
  induction i generalizing xs with
  | zero => simp
  | succ i ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      rw [List.drop_succ_cons, cons_bits]
      exact (ih xs).trans (Nat.le_add_left _ _)

theorem table_bits {n b : ℕ} (f : Fin n → B) (size : ∀ i, bits (f i) ≤ b) :
    bits (List.ofFn f) ≤ n * (b+1) + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, cons_bits, Nat.succ_mul]
    have := ih (fun i => f i.succ) (fun i => size _)
    have := size 0
    omega

def read (xs : List B) (i : ℕ) (d : B) := xs[i]?.getD d

omit [Width B] in
theorem read_table {n : ℕ} (f : Fin n → B) (i : Fin n) (d : B) :
    read (List.ofFn f) i.val d = f i := by
  simp [read, i.isLt]

namespace Fast

theorem drop : Fast (fun x : List B × ℕ => x.1.drop x.2) := by
  refine iterate snd fst (pop.comp (snd.comp snd)) (fun x i => x.1.drop i)
    (fun _ => List.drop_zero.symm) (fun _ _ _ => List.tail_drop) Poly.linear ?_
  intro x m h i _
  exact (drop_bits _ _).trans ((Nat.le_add_right _ (bits x.2)).trans h)

theorem get {l : A → List B} {n : A → ℕ} {d : A → B}
    (hl : Fast l) (hn : Fast n) (hd : Fast d) :
    Fast (fun x => read (l x) (n x) (d x)) :=
  (peek.comp ((drop.comp (hl.pair hn)).pair hd)).congr fun x => by
    simp [read, List.headD_eq_head?_getD]

theorem table {n : A → ℕ} {f : A × ℕ → B} (hn : Fast n) (hf : Fast f) :
    Fast (fun x => List.ofFn (fun j : Fin (n x) => f (x,j.val))) := by
  let body : A × ℕ × List B → List B :=
    fun z => f (z.1, n z.1 - (z.2.1+1)) :: z.2.2
  have work : Fast body := push.comp ((hf.comp (fst.pair ((hn.comp fst).sub
    (inc.comp (fst.comp snd))))).pair (snd.comp snd))
  let u (x : A) (i : ℕ) := List.ofFn fun j : Fin i => f (x, n x - i + j.val)
  have step (x : A) (i : ℕ) (hi : i < n x) : body (x,i,u x i) = u x (i+1) := by
    simp only [body, u, List.ofFn_succ, Fin.val_zero, add_zero, Fin.val_succ]
    congr 2
    funext j
    rw [show n x - (i+1) + (j.val+1) = n x - i + j.val by omega]
  obtain ⟨_, p, _, hp, bn⟩ := id hn
  obtain ⟨_, q, _, hq, bf⟩ := id hf
  let w (m : ℕ) := q (m + p m)
  have hw : Poly w := poly_comp hq (Poly.linear.add hp)
  have len (x : A) (m : ℕ) (hm : bits x ≤ m) (i : ℕ) (hi : i ≤ n x) :
      bits (u x i) ≤ p m * (w m + 1) + 1 := by
    have cap := (bn x m hm).2
    rw [nat_bits] at cap
    apply le_trans _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ (show i ≤ p m by omega)) 1)
    apply table_bits
    intro j
    exact (bf _ (m + p m) (by simp only [pair_bits, nat_bits]; omega)).2
  apply (iterate hn nil work u (fun _ => List.ofFn_zero.symm) step
    ((poly_mul hp (hw.add (.const 1))).add (.const 1)) len).congr
  intro x
  simp [u]

end Fast
end Andreev.BitProgram
