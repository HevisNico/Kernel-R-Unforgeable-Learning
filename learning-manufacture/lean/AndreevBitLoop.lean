module

public import AndreevBitProgram

/-! # Cost of iteration on bounded states

The bound on intermediate states is essential. For example, a linear
number of doublings of a unary counter would cost exponential time.
All three parts of a loop, including the clock, need a single fixed
program valid for every input length.
-/

@[expose] public section
namespace Andreev.BitProgram.Fast
open Families

variable {A B : Type} [Width A] [Width B]

theorem loop {n : A → ℕ} {s : A → B} {f : A × ℕ × B → B}
    (hn : Fast n) (hs : Fast s) (hf : Fast f)
    {w : ℕ → ℕ} (hw : Poly w)
    (bound : ∀ x m, bits x ≤ m → ∀ i ≤ n x, bits (state s f x i) ≤ w m) :
    Fast (fun x => state s f x (n x)) := by
  obtain ⟨cn, p, ⟨a⟩, hp, tn⟩ := hn
  obtain ⟨cs, _, ⟨b⟩, hq, ts⟩ := hs
  obtain ⟨cb, r, ⟨c⟩, hr, tb⟩ := hf
  let y (m : ℕ) := m + (p m + w m)
  have hy : Poly y := Poly.linear.add (hp.add hw)
  let unit (m : ℕ) := r (y m) + y m + 1
  have hu : Poly unit := ((poly_comp hr hy).add hy).add (.const 1)
  refine ⟨_, _, ⟨a.loop b c⟩, ((hp.add hq).add ((Poly.linear.add hw).add (.const 1))).add
    (poly_mul hp hu), fun x m hm => ?_⟩
  obtain ⟨time, count⟩ := tn x m hm
  rw [nat_bits] at count
  have init := (ts x m hm).1
  have last := bound x m hm (n x) le_rfl
  refine ⟨?_, by dsimp only; omega⟩
  unfold loopTime
  apply Nat.add_le_add (Nat.add_le_add (Nat.add_le_add time init)
    (Nat.add_le_add_right (Nat.add_le_add hm last) _))
  apply le_trans _ (Nat.mul_le_mul_right (unit m) (show n x ≤ p m by omega))
  conv_rhs => rw [← Finset.card_range (n x), ← smul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have l : bits (x, i, state s f x i) ≤ y m := by
    simp only [pair_bits, nat_bits, y]
    exact Nat.add_le_add hm (Nat.add_le_add (by omega) (bound x m hm _ hi'.le))
  exact Nat.add_le_add_right (Nat.add_le_add (tb _ _ l).1 l) 1

/-- State invariant version. The final function need agree with the
loop only at the terminal index. -/
theorem iterate {n : A → ℕ} {s : A → B} {f : A × ℕ × B → B}
    (hn : Fast n) (hs : Fast s) (hf : Fast f)
    (u : A → ℕ → B) (base : ∀ x, s x = u x 0)
    (step : ∀ x i, i < n x → f (x,i,u x i) = u x (i+1))
    {w : ℕ → ℕ} (hw : Poly w)
    (bound : ∀ x m, bits x ≤ m → ∀ i ≤ n x, bits (u x i) ≤ w m) :
    Fast (fun x => u x (n x)) := by
  have spec (x : A) (i : ℕ) (hi : i ≤ n x) : state s f x i = u x i := by
    induction i with
    | zero => exact base x
    | succ i ih => rw [state, ih (by omega), step x i hi]
  refine (loop hn hs hf hw ?_).congr (fun x => spec x _ le_rfl)
  intro x m hm i hi
  rw [spec x i hi]
  exact bound x m hm i hi

theorem constNat (n : ℕ) : Fast (fun _ : A => n) := by
  induction n with
  | zero => exact zero
  | succ n ih => exact inc.comp ih

theorem pick {b : A → Bool} {f g : A → B} (hb : Fast b) (hf : Fast f) (hg : Fast g) :
    Fast (fun x => if b x then f x else g x) :=
  select.comp (hb.pair (hf.pair hg))

theorem neg {f : A → Bool} (hf : Fast f) : Fast (fun x => !(f x)) :=
  (hf.pick (constBool false) (constBool true)).congr fun x => by cases f x <;> rfl

theorem and {f g : A → Bool} (hf : Fast f) (hg : Fast g) :
    Fast (fun x => f x && g x) :=
  (hf.pick hg (constBool false)).congr fun x => by cases f x <;> rfl

theorem add' : Fast (fun x : ℕ × ℕ => x.1 + x.2) := by
  refine iterate snd fst (inc.comp (snd.comp snd)) (fun x i => x.1 + i)
    (fun _ => rfl) (fun _ _ _ => rfl) Poly.linear ?_
  intro x m h i hi
  simp only [pair_bits, nat_bits] at h ⊢
  omega

theorem sub' : Fast (fun x : ℕ × ℕ => x.1 - x.2) := by
  refine iterate snd fst (dec.comp (snd.comp snd)) (fun x i => x.1 - i)
    (fun _ => rfl) (fun x i _ => ?_) Poly.linear ?_
  · change (x.1 - i).pred = x.1 - (i+1)
    rw [Nat.pred_eq_sub_one, Nat.sub_sub]
  · intro x m h i hi
    simp only [pair_bits, nat_bits] at h ⊢
    omega

theorem mul' : Fast (fun x : ℕ × ℕ => x.1 * x.2) := by
  refine iterate snd zero (add'.comp ((snd.comp snd).pair (fst.comp fst)))
    (fun x i => x.1*i) (fun _ => rfl) (fun x i _ => (Nat.mul_succ x.1 i).symm)
    ((Poly.linear.pow 2).add (.const 1)) ?_
  intro x m h i hi
  simp only [pair_bits, nat_bits, sq] at h ⊢
  exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) _

variable {u v : A → ℕ}

theorem add (hu : Fast u) (hv : Fast v) : Fast (fun x => u x + v x) :=
  add'.comp (hu.pair hv)

theorem sub (hu : Fast u) (hv : Fast v) : Fast (fun x => u x - v x) :=
  sub'.comp (hu.pair hv)

theorem mul (hu : Fast u) (hv : Fast v) : Fast (fun x => u x * v x) :=
  mul'.comp (hu.pair hv)

theorem pow (hu : Fast u) (d : ℕ) : Fast (fun x => u x ^ d) := by
  induction d with
  | zero => simpa only [pow_zero] using (constNat (A := A) 1)
  | succ n ih => simpa only [pow_succ] using ih.mul hu

theorem le (hu : Fast u) (hv : Fast v) : Fast (fun x => decide (u x ≤ v x)) :=
  (empty.comp (hu.sub hv)).congr fun x => by simp [Nat.sub_eq_zero_iff_le]

theorem lt (hu : Fast u) (hv : Fast v) : Fast (fun x => decide (u x < v x)) :=
  (hv.le hu).neg.congr fun x => by rw [Bool.eq_iff_iff]; simp

theorem eq (hu : Fast u) (hv : Fast v) : Fast (fun x => decide (u x = v x)) :=
  ((hu.le hv).and (hv.le hu)).congr fun x => by
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega

end Andreev.BitProgram.Fast
