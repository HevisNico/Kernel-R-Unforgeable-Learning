module

public import AndreevBitSymbols

/-! # The initial rows and the exceptional arguments -/

@[expose] public section
namespace Andreev.BitProgram.Local
open Symbols Finset
open Product (Data Entry entry Represents)

abbrev Input := Data × ℕ

def get (z : Input) := entry z.1.2 z.2
def minus (z : Input) := !(isPower z.1.1 2 (get z).1)
def marked (z : Input) := decide (z.2 = 0) || decide ((get z).1 = 0) ||
  (get z).2.1 || (get z).2.2

def right (z : Input) (y : ℕ) := isPower z.1.1 2 ((y+(get z).1)%z.1.1)
def both (z : Input) (y : ℕ) := isPower z.1.1 2 y && right z y

def base (z : Input) (y : ℕ) :=
  let p := z.1.1
  let e := get z
  both z y && (!(decide (z.2 = 0)) || decide (y = 0)) &&
    (!(decide (e.1 = 0)) || root p y) &&
    (!e.2.1 || observe ctrl p e.1 y) && (!e.2.2 || observe cl p e.1 y)

theorem fast_get : Fast get :=
  (Fast.snd.comp .fst).get .snd (Fast.zero.pair
    ((Fast.constBool false).pair (.constBool false)))

theorem fast_p : Fast (fun x : Input => x.1.1) := Fast.fst.comp .fst

theorem fast_minus : Fast minus :=
  ((fast_power 2).comp (fast_p.pair (Fast.fst.comp fast_get))).neg

theorem fast_marked : Fast marked :=
  (((Fast.snd.eq .zero).or ((Fast.fst.comp fast_get).eq .zero)).or
    (Fast.fst.comp (Fast.snd.comp fast_get))).or (Fast.snd.comp (Fast.snd.comp fast_get))

theorem fast_right : Fast (fun z : Input × ℕ => right z.1 z.2) := by
  have p : Fast (fun x : Input × ℕ => x.1.1.1) := fast_p.comp .fst
  exact (fast_power 2).comp (p.pair ((Fast.snd.add (Fast.fst.comp (fast_get.comp .fst))).mod p))

theorem fast_both : Fast (fun z : Input × ℕ => both z.1 z.2) :=
  ((fast_power 2).comp ((fast_p.comp .fst).pair .snd)).and fast_right

open Fast in
theorem fast_base : Fast (fun z : Input × ℕ => base z.1 z.2) := by
  have p : Fast (fun x : Input × ℕ => x.1.1.1) := fast_p.comp fst
  have e : Fast (fun x : Input × ℕ => get x.1) := fast_get.comp fst
  have args := p.pair ((fst.comp e).pair snd)
  have anchor : Fast (fun x : Input × ℕ => !(decide (x.1.2 = 0)) || decide (x.2 = 0)) :=
    ((snd.comp fst).eq zero).imp (snd.eq zero)
  have atRoot := ((fst.comp e).eq zero).imp (fast_root.comp (p.pair snd))
  have b := (fst.comp (snd.comp e)).imp ((fast_observe fast_ctrl).comp args)
  have c := (snd.comp (snd.comp e)).imp ((fast_observe fast_cl).comp args)
  exact (((fast_both.and anchor).and atRoot).and b).and c

variable {p : ℕ} [Fact p.Prime] {a : List Entry} {P : Polynomial (ZMod p)}
    {B C : Finset (ZMod p)} (h : Represents a P B C) (x y : ZMod p)

include h

theorem minus_spec : minus ((p,a),x.val) = true ↔ x ∈ bad P := by
  classical
  rw [bad, mem_filter]
  simp only [minus, get, (h x).1, Bool.not_eq_true', ← Bool.not_eq_true, power_spec, Sq,
    mem_univ, true_and]

theorem marked_spec : marked ((p,a),x.val) = true ↔ x ∈ special P B C := by
  simp only [marked, get, (h x).1, Bool.or_eq_true, decide_eq_true_eq, ZMod.val_eq_zero,
    (h x).2.1, (h x).2.2, special, zeros, mem_insert, mem_union, mem_filter, mem_univ,
    true_and, or_assoc]

theorem right_spec : right ((p,a),x.val) y.val = true ↔ Sq (y+P.eval x) := by
  simp only [right, get, (h x).1, ← ZMod.val_add, power_spec, Sq]

theorem both_spec : both ((p,a),x.val) y.val = true ↔ Both (P.eval x) y := by
  simp only [both, Bool.and_eq_true, power_spec, right_spec h, Both, Sq]

theorem base_spec : base ((p,a),x.val) y.val = true ↔ y ∈ initial P B C x := by
  simp only [base, get, (h x).1, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, (h x).2.1, (h x).2.2, decide_eq_true_eq, ZMod.val_eq_zero,
    both_spec h, root_spec, observe_spec ctrl_spec, observe_spec cl_spec,
    initial, mem_filter, mem_simultaneous, and_assoc, imp_iff_not_or]

end Andreev.BitProgram.Local
