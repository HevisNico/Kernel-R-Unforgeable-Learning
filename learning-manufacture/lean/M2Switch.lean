module

public import M2Cycle

/-! The paired signals of each edge compute only on its unique open branch. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Deletion
open Binary Quartic
open scoped BigOperators Classical

variable {p : ℕ} [NeZero p] {V G : Type}

structure Branch (V G : Type) where
  one : V
  left : G → V
  right : G → V
  result : G → V

def Branch.valid (F : Branch V G) (v : V → ℕ) :=
  (∀ a, v a ≤ 1) ∧ v F.one = 1 ∧ ∀ g, v (F.left g) + v (F.right g) = v (F.result g)

abbrev Signal (p : ℕ) (V : Type) := Option (ZMod p ⊕ ZMod p × Bool × V)

def sw (i : ZMod p) : Signal p V := some (.inl i)
def rail (i : ZMod p) (b : Bool) (v : V) : Signal p V := some (.inr (i,b,v))

def label : Signal p V → ZMod p
  | none => 0
  | some (.inl i) => i
  | some (.inr (i,b,_)) => if b then i else i+1

def encode (y : ZMod p) (v : V → ℕ) : Signal p V → ℕ
  | none => 1
  | some (.inl i) => active y i
  | some (.inr (i,b,a)) => if i = y then v a else active y (if b then i else i+1)

theorem marked (odd : p % 2 = 1) (y : ZMod p) (v : V → ℕ) (s : Signal p V)
    (h : active y (label s) = 1) : encode y v s = 1 := by
  rcases s with _|i|⟨i,b,a⟩
  · rfl
  · exact h
  by_cases e : i = y
  · subst i
    have e := adjacent odd y y
    rw [ite_eq_left rfl] at e
    cases b <;> simp only [label,ite_true,Bool.false_eq_true,ite_false] at h <;> omega
  simpa [encode,e,label] using h

def pair (x y : ℕ) := x = y ∧ x ≤ 1

structure Valid (F : ZMod p → Branch V G) (s : Signal p V → ℕ) : Prop where
  unit : s none = 1
  cap : ∀ i, s (sw i) + s (sw (i+1)) ≤ 1
  tie : ∀ i a, pair (s (rail i true a) + s (sw (i+1))) (s (rail i false a) + s (sw i))
  pin : ∀ i, pair (s (rail i true (F i).one) + s (sw (i+1))) (s none)
  gate : ∀ i g, pair (s (rail i true ((F i).left g)) + s (rail i false ((F i).right g)))
    (s (rail i true ((F i).result g)) + s (sw (i+1)))

variable {F : ZMod p → Branch V G} {s : Signal p V → ℕ} {y : ZMod p} {v : V → ℕ}

theorem encode_valid (odd : p % 2 = 1) (ok : (F y).valid v) : Valid F (encode y v) := by
  have z : active y y = 0 ∧ active y (y+1) = 0 := by
    have h := adjacent odd y y
    rw [ite_eq_left rfl] at h
    omega
  refine ⟨rfl,?_,?_,?_,?_⟩
  · intro i
    change active y i + active y (i+1) ≤ 1
    rw [adjacent odd]; split <;> omega
  · intro i a
    by_cases h : i = y
    · subst i; simp [pair,rail,encode,sw,z,ok.1]
    have e := (adjacent odd y i).trans (ite_eq_right h)
    simp [pair,rail,encode,sw,h,e,add_comm]
  · intro i
    by_cases h : i = y
    · subst i; simp [pair,rail,encode,sw,z,ok.2.1]
    have e := (adjacent odd y i).trans (ite_eq_right h)
    simp [pair,rail,encode,sw,h,e]
  intro i g
  by_cases h : i = y
  · subst i; simp [pair,rail,encode,sw,z,ok.2.2,ok.1]
  have e := (adjacent odd y i).trans (ite_eq_right h)
  simp [pair,rail,encode,sw,h,e]

omit [NeZero p] in
theorem Valid.opened (h : Valid F s) (i : ZMod p) (e : s (sw i) + s (sw (i+1)) = 0) :
    (F i).valid (fun a => s (rail i true a)) := by
  have l (a : V) := h.tie i a
  unfold pair at l
  unfold Branch.valid
  dsimp only
  refine ⟨fun a => by have := l a; omega,?_,?_⟩
  · have := (h.pin i).1
    have := h.unit
    omega
  intro g
  have := (h.gate i g).1
  have := l ((F i).right g)
  omega

theorem Valid.unique (h : Valid F s) (odd : p % 2 = 1)
    (only : ∀ i w, (F i).valid w → i = y ∧ w = v) : s = encode y v := by
  have r := switch_unique odd y (fun i => s (sw i)) h.cap
    (fun i e => (only i _ (h.opened i e)).1)
  have rr (i : ZMod p) : s (sw i) = active y i := congrFun r i
  funext t
  rcases t with _|i|⟨i,b,a⟩
  · exact h.unit
  · exact rr i
  change s (rail i b a) = if i = y then v a else active y (if b then i else i+1)
  have eq := h.tie i a
  unfold pair at eq
  have u := adjacent odd y i
  rw [← rr,← rr] at u
  by_cases e : i = y
  · subst i
    rw [ite_eq_left rfl] at u ⊢
    have := congrFun (only y _ (h.opened y u)).2 a
    cases b <;> omega
  rw [ite_eq_right e] at u ⊢
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,← rr] <;> omega

end ProbeBounds.Time.Deletion
