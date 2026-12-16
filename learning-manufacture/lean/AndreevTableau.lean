module

public import AndreevVerifier

/-! # A Boolean verifier with a unique Horner trace

For fixed dimensions the formula reads the matrix bits and a certificate.
Each coefficient and each intermediate value is recorded by a row with
exactly one true bit. A transition checks a single field operation using
constants in the formula. Its arithmetic depends only on the dimensions
and the loop indices. The extra rows preserve the number of solutions.
-/

@[expose] public section
namespace Andreev.Tableau

inductive Formula (I : Type) where
  | const (b : Bool)
  | lit (i : I) (b : Bool)
  | both (f g : Formula I)
  | either (f g : Formula I)

open Formula

variable {I A : Type} {t p : ℕ}

def eval (E : I → Bool) : Formula I → Bool
  | const b => b
  | lit i b => decide (E i = b)
  | both f g => eval E f && eval E g
  | either f g => eval E f || eval E g

def nodes : Formula I → ℕ
  | const _ | lit _ _ => 1
  | both f g | either f g => nodes f + nodes g + 1

def fold (b : Bool) (xs : List A) (f : A → Formula I) :=
  xs.foldr (fun x => if b then both (f x) else either (f x)) (const b)

theorem fold_nodes (b : Bool) (xs : List A) (f : A → Formula I) {n : ℕ}
    (h : ∀ a, nodes (f a) = n) : nodes (fold b xs f) = xs.length * (n+1) + 1 := by
  induction xs with
  | nil => simp [fold, nodes]
  | cons x xs ih =>
    cases b <;> simp [fold, nodes, h, Nat.succ_mul] at ih ⊢ <;> omega

theorem fold_all (E : I → Bool) (xs : List A) (f : A → Formula I) :
    eval E (fold true xs f) = true ↔ ∀ a ∈ xs, eval E (f a) = true := by
  induction xs with
  | nil => simp [fold, eval]
  | cons a xs ih => simp [fold, eval] at ih ⊢; exact fun _ => ih

theorem fold_any (E : I → Bool) (xs : List A) (f : A → Formula I) :
    eval E (fold false xs f) = true ↔ ∃ a ∈ xs, eval E (f a) = true := by
  induction xs with
  | nil => simp [fold, eval]
  | cons a xs ih => simp [fold, eval] at ih ⊢; exact or_congr_right' (fun _ => ih)

def elems (p : ℕ) : List (ZMod p) := (List.finRange p).map fun i => (i.val : ZMod p)

variable [Fact p.Prime]

theorem covers (x : ZMod p) : x ∈ elems p := by
  exact List.mem_map.mpr ⟨⟨x.val, ZMod.val_lt x⟩, List.mem_finRange _, ZMod.natCast_zmod_val _⟩

abbrev Row (p : ℕ) (I : Type) := ZMod p → I
abbrev Layer (p : ℕ) (I : Type) := ZMod p → Row p I

def singleton (r : Row p I) (a : ZMod p) :=
  fold true (elems p) fun y => lit (r y) (decide (y = a))

def transition (S T : Layer p I) (a : ZMod p) :=
  fold true (elems p) fun x => fold true (elems p) fun b =>
    either (lit (T x b) false) (singleton (S x) (a + x*b))

def table : {t : ℕ} → (Fin t → Row p I) → (Fin (t+1) → Layer p I) → Formula I
  | 0, _, S => fold true (elems p) fun x => singleton (S 0 x) 0
  | _+1, C, S => both (table (Fin.tail C) (Fin.tail S))
      (fold false (elems p) fun a => both (singleton (C 0) a) (transition (S 0) (S 1) a))

def trace : {t : ℕ} → (Fin t → ZMod p) → Fin (t+1) → ZMod p → ZMod p
  | 0, _ => fun _ _ => 0
  | _+1, c => Fin.cons (fun x => horner x c) (trace (Fin.tail c))

theorem head (c : Fin t → ZMod p) (x : ZMod p) : trace c 0 x = horner x c := by
  cases t <;> rfl

variable (E : I → Bool)

theorem singleton_spec (r : Row p I) (a : ZMod p) :
    eval E (singleton r a) = true ↔ ∀ y, E (r y) = decide (y = a) := by
  simp [singleton, fold_all, covers, eval]

theorem transition_spec (S T : Layer p I) (a : ZMod p) (f : ZMod p → ZMod p)
    (prev : ∀ x y, E (T x y) = decide (y = f x)) :
    eval E (transition S T a) = true ↔ ∀ x y, E (S x y) = decide (y = a + x * f x) := by
  simp [transition, fold_all, covers, eval, prev, singleton_spec, Classical.or_iff_not_imp_left]

theorem table_spec (C : Fin t → Row p I) (S : Fin (t+1) → Layer p I) :
    eval E (table C S) = true ↔ ∃ c : Fin t → ZMod p,
      (∀ i y, E (C i y) = decide (y = c i)) ∧
      ∀ i x y, E (S i x y) = decide (y = trace c i x) := by
  induction t with
  | zero =>
    simp [table, fold_all, covers, singleton_spec, trace, Fin.forall_fin_one]
    rfl
  | succ t ih =>
    rw [table, eval, Bool.and_eq_true, ih, fold_any]
    constructor
    · rintro ⟨⟨c, hc, hs⟩, a, _, h⟩
      rw [eval, Bool.and_eq_true, singleton_spec, transition_spec E _ (S 1) _ (trace c 0)
        (hs 0)] at h
      refine ⟨Fin.cons a c, ?_, ?_⟩
      · rw [Fin.forall_fin_succ]
        exact ⟨h.1, hc⟩
      rw [Fin.forall_fin_succ]
      refine ⟨?_, ?_⟩
      · intro x y
        simpa [trace, horner, head] using h.2 x y
      · simpa only [trace, Fin.cons_succ, Fin.tail_cons, Fin.tail] using hs
    · rintro ⟨c, hc, hs⟩
      have tail : ∀ i x y, E (Fin.tail S i x y) = decide (y = trace (Fin.tail c) i x) := by
        intro i x y
        simpa only [trace, Fin.cons_succ, Fin.tail] using hs i.succ x y
      refine ⟨⟨Fin.tail c, fun i => hc i.succ, tail⟩, c 0, covers _, ?_⟩
      rw [eval, Bool.and_eq_true, singleton_spec, transition_spec E _ (S 1) _
        (trace (Fin.tail c) 0) (tail 0)]
      exact ⟨hc 0, fun x y => by simpa [head, horner] using hs 0 x y⟩

def output (Y S : Layer p I) :=
  fold true (elems p) fun x => fold true (elems p) fun y =>
    either (lit (S x y) false) (lit (Y x y) true)

theorem output_spec (Y S : Layer p I) (f : ZMod p → ZMod p)
    (h : ∀ x y, E (S x y) = decide (y = f x)) :
    eval E (output Y S) = true ↔ ∀ x, E (Y x (f x)) = true := by
  simp [output, fold_all, covers, eval, h, Classical.or_iff_not_imp_left]

abbrev Index (t p : ℕ) := (Fin t × ZMod p) ⊕ (Fin (t+1) × ZMod p × ZMod p)
abbrev Data (t p : ℕ) := (ZMod p × ZMod p) ⊕ Index t p

def formula (t p : ℕ) [Fact p.Prime] : Formula (Data t p) :=
  let S := fun i x y => Sum.inr (Sum.inr (i,x,y))
  both (table (fun i y => Sum.inr (Sum.inl (i,y))) S)
    (output (fun x y => Sum.inl (x,y)) (S 0))

def assign (Y : Matrix p) (u : Index t p → Bool) : Data t p → Bool
  | .inl (x,y) => Y x y
  | .inr i => u i

def record (c : Fin t → ZMod p) : Index t p → Bool
  | .inl (i,y) => decide (y = c i)
  | .inr (i,x,y) => decide (y = trace c i x)

theorem recover {c d : Fin t → ZMod p} (h : record c = record d) : c = d := by
  funext i
  have e := congrFun h (.inl (i, c i))
  simpa [record] using e

theorem correct (Y : Matrix p) (u : Index t p → Bool) :
    eval (assign Y u) (formula t p) = true ↔
      ∃ c : Fin t → ZMod p, u = record c ∧ Meets (marked Y) (polyOf c) := by
  let S : Fin (t+1) → Layer p (Data t p) := fun i x y => Sum.inr (Sum.inr (i,x,y))
  rw [formula, eval, Bool.and_eq_true, table_spec]
  constructor
  · rintro ⟨⟨c, hc, hs⟩, h⟩
    refine ⟨c, ?_, ?_⟩
    · funext i
      rcases i with ⟨i,y⟩ | ⟨i,x,y⟩
      · exact hc i y
      · exact hs i x y
    rw [output_spec _ _ (S 0) _ (hs 0)] at h
    simpa [Meets, marked, assign, head, horner_eq] using h
  · rintro ⟨c, rfl, h⟩
    refine ⟨⟨c, fun _ _ => rfl, fun _ _ _ => rfl⟩, ?_⟩
    rw [output_spec _ _ (S 0) (trace c 0) (fun _ _ => rfl)]
    simpa [Meets, marked, assign, head, horner_eq] using h

abbrev Accepting (t : ℕ) (Y : Matrix p) := {u : Index t p → Bool //
  eval (assign Y u) (formula t p) = true}

def recordOf (t : ℕ) (Y : Matrix p) (f : Witness t (marked Y)) : Accepting t Y :=
  let c : Fin t → ZMod p := fun i => f.val.coeff i.val
  ⟨record c, (correct _ _).mpr ⟨c, rfl, by
    rw [show polyOf c = f.val from polyOf_recover f.val f.property.1]
    exact f.property.2⟩⟩

theorem bijective (ht : 0 < t) (Y : Matrix p) : Function.Bijective (recordOf t Y) := by
  constructor
  · intro f g e
    have eq := recover (congrArg Subtype.val e)
    apply Subtype.ext
    exact (polyOf_recover f.val f.property.1).symm.trans
      ((congrArg polyOf eq).trans (polyOf_recover g.val g.property.1))
  · intro u
    obtain ⟨c, hc, good⟩ := (correct Y u.val).mp u.property
    refine ⟨⟨polyOf c, polyOf_small ht _, good⟩, Subtype.ext ?_⟩
    change record (fun i : Fin t => (polyOf c).coeff i.val) = u.val
    simp only [polyOf_coeff, hc]

theorem count (ht : 0 < t) (Y : Matrix p) :
    Nat.card (Accepting t Y) = Nat.card (Witness t (marked Y)) :=
  (Nat.card_congr (Equiv.ofBijective _ (bijective ht Y))).symm

theorem count_rows (ht : 0 < t) (A : Rows (ZMod p)) :
    Nat.card (Accepting t (matrixOf A)) = Nat.card (Witness t A) := by
  simpa only [marked_matrixOf] using count ht (matrixOf A)

omit [Fact p.Prime] in
theorem fold_size (b : Bool) (f : ZMod p → Formula I) (n : ℕ)
    (h : ∀ a, nodes (f a) = n) : nodes (fold b (elems p) f) = p * (n+1) + 1 := by
  rw [fold_nodes b _ f h]
  simp [elems]

omit [Fact p.Prime] in
theorem singleton_size (r : Row p I) (a : ZMod p) : nodes (singleton r a) = 2*p + 1 := by
  rw [singleton, fold_size _ _ 1 (fun _ => rfl)]
  ring

theorem transition_size (S T : Layer p I) (a : ZMod p) :
    nodes (transition S T a) = 2*p^3 + 4*p^2 + 2*p + 1 := by
  rw [transition, fold_size _ _ (p*(2*p+4)+1)]
  · ring
  intro x
  rw [fold_size _ _ (2*p+3)]
  intro b
  rw [nodes, nodes, singleton_size]
  ring

theorem table_size (C : Fin t → Row p I) (S : Fin (t+1) → Layer p I) :
    nodes (table C S) = t * (2*p^4 + 4*p^3 + 4*p^2 + 4*p + 2) + 2*p^2 + 2*p + 1 := by
  induction t with
  | zero =>
    rw [table, fold_size _ _ (2*p+1) (fun _ => singleton_size _ _)]
    ring
  | succ t ih =>
    rw [table, nodes, ih, fold_size _ _ (2*p^3 + 4*p^2 + 4*p + 3)]
    · ring
    intro a
    rw [nodes, singleton_size, transition_size]
    ring

omit [Fact p.Prime] in
theorem output_size (Y S : Layer p I) : nodes (output Y S) = 4*p^2 + 2*p + 1 := by
  rw [output, fold_size _ _ (4*p+1)]
  · ring
  intro x
  rw [fold_size _ _ 3 (fun _ => rfl)]
  ring

/-- A node is a constant, a signed input bit or a binary connective. -/
theorem formula_size (t : ℕ) :
    nodes (formula t p) = t * (2*p^4 + 4*p^3 + 4*p^2 + 4*p + 2) + 6*p^2 + 4*p + 3 := by
  rw [formula, nodes, table_size, output_size]
  ring

theorem certificate_bits (t : ℕ) : Fintype.card (Index t p) = t*p + (t+1)*p^2 := by
  simp [Index, Fintype.card_sum, Fintype.card_prod, ZMod.card, sq]

theorem polynomial_size (ht : t ≤ p) :
    Fintype.card (Index t p) ≤ 3*p^3 ∧ nodes (formula t p) ≤ 29*p^5 := by
  rw [certificate_bits, formula_size]
  have pos := (Fact.out : p.Prime).pos
  have pow (i j : ℕ) (h : i ≤ j) : p^i ≤ p^j := Nat.pow_le_pow_right pos h
  constructor
  · have h := Nat.mul_le_mul_right p ht
    have k := Nat.mul_le_mul_right (p^2) (Nat.succ_le_succ ht)
    nlinarith [pow 2 3 (by decide)]
  · apply le_trans (b := p * (2*p^4 + 4*p^3 + 4*p^2 + 4*p + 2) + 6*p^2 + 4*p + 3)
    · gcongr
    ring_nf
    have h₀ := pow 0 5 (by decide)
    have h₁ := pow 1 5 (by decide)
    have h₂ := pow 2 5 (by decide)
    have h₃ := pow 3 5 (by decide)
    have h₄ := pow 4 5 (by decide)
    simp only [pow_zero, pow_one] at h₀ h₁
    omega

end Andreev.Tableau
