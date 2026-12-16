module

public import AndreevMachineClock

/-! # Compiling bounded iteration to finite control

The invariant retains the current state, the unchanged input, the
index and the remaining number of iterations. The sum reserves four
extra steps per iteration for setting up and later erasing the clock.
-/

@[expose] public section
namespace Andreev.Machine
open Program BitProgram Finset

def atEntry (P : Program) (s : Store) : P.Config := (some P.entry,s)

theorem again {P : Program} {s t : Store} {n : ℕ} (h : P.Runs s t n)
    (yes : running (view s) = true) :
    let M := repeatWhile running P
    M.Steps (atEntry M s) (atEntry M t) (n+1) := by
  let M := repeatWhile running P
  let f : Option P.Q → Option M.Q := some
  have eq : M.advance M.entry s = (f (some P.entry),s) := by
    simp only [M,advance,repeatWhile,yes,↓reduceIte]
    rfl
  change M.Steps _ _ _
  apply Steps.step
  rw [eq]
  exact Steps.lift (R := M) h f (fun q _ => ⟨some q,rfl,rfl⟩)

def doStep (A : Type) [Width A] (F : Program) :=
  ((decClock.seq (exchange (save (formatOf (A × ℕ))))).seq F).seq
    (exchange (insertBit (formatOf A)))

def finish (A : Type) [Width A] := decClock.seq (exchange (drop (formatOf (A × ℕ))))

def prepare (A : Type) [Width A] (N S : Program) :=
  let p := formatOf A
  ((((((save p).seq N).seq setClock).seq (restore p)).seq (exchange (push false))).seq
    (save p)).seq S

variable {A B : Type} [Width A] [Width B]
variable {n : A → ℕ} {s : A → B} {f : A × ℕ × B → B}
variable {p q : A → ℕ} {r : A × ℕ × B → ℕ} {N S F : Program}

def reg (x : A) (y : B) (i j : ℕ) (a d e : Tape) :=
  frame (wire y ++ a) (wire (x,i) ++ d) (number j ++ e)

theorem opening (hn : Executes N n p) (hs : Executes S s q) (x : A) (a d e : Tape) :
    (prepare A N S).Runs (frame (wire x ++ a) d e) (reg x (s x) 0 (n x) a d e)
      (64*(p x + q x) + 16*bits x + 2*n x + 9) := by
  have h := (save_item x a d e).seq (hn x a _ e)
  have g := (h.seq (clock_run (n x) a _ e)).seq (restore_item x _ d _)
  have z := (emit false d (wire x ++ a) (number (n x) ++ e)).exchange
  have u := ((g.seq z).seq (save_item x a _ _)).seq (hs x a _ _)
  unfold reg
  rw [wire_pair,List.append_assoc]
  exact u.mono (by omega)

theorem closing (x : A) (y : B) (i : ℕ) (a d e : Tape) :
    (finish A).Runs (reg x y i 0 a d e) (frame (wire y ++ a) d e) (2*bits x + 2*i + 3) := by
  have h : decClock.Runs (reg x y i 0 a d e) (frame (wire y ++ a) (wire (x,i) ++ d) e) 1 :=
    runAct _ _
  exact (h.seq (discard (x,i) d (wire y ++ a) e).exchange).mono
    (by simp only [pair_bits,nat_bits]; omega)

def spent (x : A) (s : A → B) (f : A × ℕ × B → B) (r : A × ℕ × B → ℕ) (i : ℕ) :=
  64*r (x,i,state s f x i) + 10*bits x + 6*i + 12

theorem step_runs (hf : Executes F f r) (s : A → B) (x : A) (i j : ℕ) (a d e : Tape) :
    (doStep A F).Runs (reg x (state s f x i) i (j+1) a d e)
      (reg x (state s f x (i+1)) (i+1) j a d e) (spent x s f r i) := by
  have h : decClock.Runs (reg x (state s f x i) i (j+1) a d e)
      (reg x (state s f x i) i j a d e) 1 := runAct _ _
  have g := h.seq (copy_pair x i (state s f x i) a d (number j ++ e))
  have k := g.seq (hf (x,i,state s f x i) a _ _)
  rw [state]
  exact (k.seq (bump_index x i _ d _)).mono (by simp only [spent,pair_bits,nat_bits]; omega)

theorem repeat_steps (hf : Executes F f r) (s : A → B) (x : A) (m : ℕ) (a d e : Tape)
    (i : ℕ) (hi : i ≤ m) :
    let M := repeatWhile running (doStep A F)
    M.Steps (atEntry M (reg x (s x) 0 m a d e))
      (atEntry M (reg x (state s f x i) i (m-i) a d e))
      (∑ j ∈ range i, (spent x s f r j + 1)) := by
  induction i with
  | zero => exact .refl _ _
  | succ i ih =>
    have prev := ih (by omega)
    rw [show m-i = m-(i+1)+1 by omega] at prev
    rw [sum_range_succ]
    exact prev.trans (again (step_runs hf s x i (m-(i+1)) a d e) rfl)

theorem spend_bound (x : A) (s : A → B) (f : A × ℕ × B → B)
    (r : A × ℕ × B → ℕ) (m : ℕ) :
    (∑ i ∈ range m, (spent x s f r i + 1)) + 4*m ≤
      64 * ∑ i ∈ range m, (r (x,i,state s f x i) + bits (x,i,state s f x i) + 1) := by
  induction m with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ,sum_range_succ,mul_add 64]
    simp only [spent,pair_bits,nat_bits] at ih ⊢
    omega

theorem Compiled.loop (hn : Compiled n p) (hs : Compiled s q) (hf : Compiled f r) :
    Compiled (fun x => state s f x (n x)) (loopTime n s f p q r) := by
  obtain ⟨N,hN⟩ := hn
  obtain ⟨S,hS⟩ := hs
  obtain ⟨F,hF⟩ := hf
  let M := repeatWhile running (doStep A F)
  refine ⟨((prepare A N S).seq M).seq (finish A),fun x a d e => ?_⟩
  have mid := repeat_steps hF s x (n x) a d e (n x) le_rfl
  rw [Nat.sub_self] at mid
  have done : M.Runs (reg x (s x) 0 (n x) a d e)
      (reg x (state s f x (n x)) (n x) 0 a d e)
      ((∑ j ∈ range (n x), (spent x s f r j + 1)) + 1) :=
    mid.trans (stop (b := running) (P := doStep A F)
      (s := reg x (state s f x (n x)) (n x) 0 a d e) rfl)
  have all := ((opening hN hS x a d e).seq done).seq (closing x _ (n x) a d e)
  have bd := spend_bound x s f r (n x)
  exact all.mono (by dsimp only [loopTime,charge]; omega)

end Andreev.Machine
