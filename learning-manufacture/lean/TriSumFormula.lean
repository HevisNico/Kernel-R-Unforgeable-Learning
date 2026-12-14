module

public import MajorityVote
public import TriSumReduction
public import Mathlib.Data.Nat.Log

/-! A logarithmic-depth formula for the exact balanced function of §2. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.Depth
open Words

variable {X Y I J : Type} {v : I → X → Bool} {u : J → Y → Bool} {d : ℕ}

theorem lift {f : X → Bool} (hf : Formula v d f) (p : Y → X)
    (w : ∀ i, ∃ j, ∀ y, v i (p y) = u j y) : Formula u d (fun y => f (p y)) := by
  induction hf with
  | input i =>
    obtain ⟨j,h⟩ := w i
    simp_rw [h]
    exact .input _
  | const _ => exact .const _
  | neg _ ih => exact .neg ih
  | both _ _ ih ik => exact .both ih ik
  | pad _ ih => exact .pad ih

theorem xor_gate {f g : X → Bool} (a : Formula v d f) (b : Formula v d g) :
    Formula v (d+2) (fun x => f x ^^ g x) := by
  have eq : (fun x => f x ^^ g x) = fun x => (f x || g x) && !(f x && g x) := by
    funext x
    cases f x <;> cases g x <;> rfl
  rw [eq]
  exact .both (disj a b) (.neg (.both a b))

def parity (fs : List (X → Bool)) (x : X) :=
  (fs.map (fun f => f x)).foldr Bool.xor false

private theorem join (fs gs : List (X → Bool)) :
    parity (fs ++ gs) = fun x => parity fs x ^^ parity gs x := by
  induction fs with
  | nil => funext x; simp [parity]
  | cons f fs ih =>
    funext x
    have e := congrFun ih x
    simp only [parity,List.cons_append,List.map_cons,List.foldr_cons] at e ⊢
    rw [e,Bool.xor_assoc]

theorem balanced_xor (fs : List (X → Bool)) (k : ℕ) (len : fs.length ≤ 2^k)
    (h : ∀ f ∈ fs, Formula v d f) : Formula v (d+2*k) (parity fs) := by
  induction k generalizing fs with
  | zero =>
    simp only [pow_zero] at len
    rw [mul_zero,add_zero]
    match fs with
    | [] =>
      have c (t : ℕ) : Formula v t (fun _ => false) := by
        induction t with
        | zero => exact .const _
        | succ _ ih => exact .pad ih
      exact c d
    | [f] =>
      have e : parity [f] = f := by funext x; simp [parity]
      rw [e]
      exact h f (by simp)
    | _::_::_ => simp at len
  | succ k ih =>
    rw [pow_succ] at len
    have a := ih (fs.take (2^k)) (by simp) (fun f hf => h f (List.mem_of_mem_take hf))
    have b := ih (fs.drop (2^k)) (by rw [List.length_drop]; omega)
      (fun f hf => h f (List.mem_of_mem_drop hf))
    have e := join (fs.take (2^k)) (fs.drop (2^k))
    rw [List.take_append_drop] at e
    rw [e, Nat.mul_succ,← Nat.add_assoc]
    exact xor_gate a b

end GrowingDegree.Depth

namespace GrowingDegree.TriSum
open Words

private def blockAt (d : ℕ) (i : Option (Fin (d-1))) (x : Bits d) : Block (width d) :=
  match i with
  | none => x.1
  | some j => x.2 j

def depthBound (k : ℕ) := 32*k+108

theorem hard_depth (d k : ℕ) (hd : 1 ≤ d) (hk : d ≤ 2^k) :
    Formula (read d) (depthBound k) (hard d) := by
  let L := 2*k+7
  have size : 2*width d+1 ≤ 2^L := by
    unfold width L
    rw [pow_add,mul_comm 2 k,pow_mul]
    have := Nat.pow_le_pow_left hk 2
    nlinarith
  let g := fun i x => majority (blockAt d i x)
  let fs := g none :: List.ofFn (fun j => g (some j))
  have a : ∀ i, Formula (read d) (3*(4*L+1+L)) (g i) := by
    intro i
    refine Depth.lift (Depth.formula _ _ size) (blockAt d i) ?_
    intro j
    exact ⟨(i,j),by cases i <;> intro x <;> rfl⟩
  have ok : ∀ f ∈ fs, Formula (read d) (3*(4*L+1+L)) f := by
    intro f h
    rcases List.mem_cons.mp h with rfl | m
    · exact a _
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp m
    exact a _
  have parity : Depth.parity fs = hard d := by
    funext x
    simp [Depth.parity,fs,List.map_ofFn,g,hard,xorMaj,blockAt,Function.comp_def]
  rw [← parity, show depthBound k = 3*(4*L+1+L)+2*k by unfold depthBound L; omega]
  exact Depth.balanced_xor fs k (by simp [fs]; omega) ok

theorem logarithmic_depth (d : ℕ) (hd : 1 ≤ d) :
    Formula (read d) (32*Nat.log 2 d+140) (hard d) := by
  have h := hard_depth d (Nat.log 2 d+1) hd
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) d).le
  rwa [show 32*Nat.log 2 d+140 = depthBound (Nat.log 2 d+1) by unfold depthBound; omega]

end GrowingDegree.TriSum
