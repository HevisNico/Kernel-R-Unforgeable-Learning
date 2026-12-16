module

public import AndreevOrbit

/-! # Constructing the local data from three sets of field elements

The remaining field search does not depend on the input triples. It
provides representatives, auxiliary parameters, parity and two binary
rank conditions. The exponents and the ternary columns are constructed
here after the triples are supplied.
-/

@[expose] public section
noncomputable section
namespace Andreev
open Polynomial Finset Orbit
open scoped Classical

structure Sites (v : ℕ) (K : Type) where
  a : Var v → K
  u : Aux v → K
  x : Var v → K

namespace Sites

variable {K : Type} [Field K] {v D : ℕ} [NeZero D]
variable (s : Sites v K) (ζ : K) (c : Coord K 2) (t : Coord K 3)

def L (k : Var v) (j : Fin D) (i : Var v) (l : Fin D) :=
  c.val (1 - s.x k * phase ζ j / (s.a i * phase ζ l))

def B (D : ℕ) (row col : Aux v) :=
  c.val (1 - s.u col * (Sum.elim s.a s.x row) ^ D)

def linear (k : Var v) (j : Fin D) (z : Copies v D) :=
  ∑ i, ∑ l, s.L ζ c k j i l * bit (z i l)

def matrix (D : ℕ) (y : Vector v) : Vector v := fun row => ∑ i, s.B c D row i * y i

/-- All tests here involve the field points alone, before clause programming. -/
structure Valid (D : ℕ) [NeZero D] : Prop where
  nz : ∀ i, s.a i ≠ 0
  distinct : Function.Injective fun i => s.a i ^ D
  outside : ∀ i, s.a i ^ D ≠ 1
  mass : ∀ i, t.val (1 - (s.a i)⁻¹ ^ D) ≠ 0
  noncube : ∀ i y, y ^ 3 ≠ s.u i
  invisible : ∀ i, t.val (1 - s.u i) = 0
  avoid : ∀ k i, s.x k ^ D ≠ s.a i ^ D
  parity : ∀ k, (∑ i, c.val (1 - (s.x k / s.a i) ^ D)) + ∑ j, s.B c D (.inr k) j = 0
  basis : Function.Bijective (s.matrix c D)
  span : ∀ (i : Var v) (l : Fin D), ∃ w : Var v → Fin D → ZMod 2, ∀ z : Copies v D,
    bit (z i l) - bit (z i 0) =
      ∑ k, ∑ j, w k j * (s.linear ζ c k j z - s.linear ζ c k 0 z)

variable {s ζ c t} (ok : s.Valid ζ c t D) (hz : IsPrimitiveRoot ζ D)

def point (s : Sites v K) (ζ : K) (i : Slot v D) := s.a i.1 * phase ζ i.2

include ok hz in
theorem distinct : Function.Injective (s.point ζ : Slot v D → K) := by
  rintro ⟨i, l⟩ ⟨j, m⟩ e
  change s.a i * phase ζ l = s.a j * phase ζ m at e
  have he := congrArg (· ^ D) e
  simp only [mul_pow, phase_pow hz, mul_one] at he
  obtain rfl := ok.distinct he
  obtain rfl := scaled_inj hz (ok.nz i) e
  rfl

variable (power : ∃ h : ℕ, D = 3 ^ h) (three : 3 ∣ D)
    (e : Var v → Fin D → ℕ) (cap : ∀ i l, Odd (e i l) ∧ e i l ≤ 5)

def family (ok : s.Valid ζ c t D) (hz : IsPrimitiveRoot ζ D)
    (power : ∃ h : ℕ, D = 3 ^ h) (three : 3 ∣ D)
    (e : Var v → Fin D → ℕ) (cap : ∀ i l, Odd (e i l) ∧ e i l ≤ 5) : Family v D K where
  a := s.point ζ
  u := s.u
  e := Function.uncurry e
  nonzero i := mul_ne_zero (ok.nz i.1) (phase_ne hz i.2)
  distinct := distinct ok hz
  noncube := ok.noncube
  power := power
  three := three
  odd i := (cap i.1 i.2).1
  cap i := (cap i.1 i.2).2

def values (s : Sites v K) (ζ : K) (t : Coord K 3) (i : Var v) (j : ZMod D) :=
  t.val (1 - rot ζ j / s.a i)

variable {F : List (Triple v)} (len : F.length ≤ D)

def table (s : Sites v K) (ζ : K) (c : Coord K 2) (t : Coord K 3)
    (e : Var v → Fin D → ℕ) (len : F.length ≤ D) : Table F D where
  L := s.L ζ c
  B := s.B c D
  rootBit i j := c.val (1 - (s.a i / s.a j) ^ D)
  trit j i l := (e i l : ZMod 3) * s.values ζ t i
    (ZMod.finEquiv D (Fin.castLE len j) - ZMod.finEquiv D l)

include ok hz in
theorem ranks (prog : ∀ j i, (∑ l, (s.table ζ c t e len).trit j i l) = (F.get j).coeff i) :
    (s.table ζ c t e len).Ranks := by
  refine ⟨ok.span, ?_, ok.basis, prog⟩
  intro k j i
  exact (sum_rot hz c (ok.nz i) (ok.avoid k i) j).trans
    (sum_rot hz c (ok.nz i) (ok.avoid k i) 0).symm


theorem aux_eval (j : Aux v) (y : K) :
    ((family ok hz power three e cap).factor (.inr j)).eval y = 1 - s.u j * y ^ D := by
  simp only [Family.factor, Family.base, Family.exponent, pow_one, binomial, eval_sub,
    eval_one, eval_mul, eval_C, eval_pow, eval_X]
  rfl

theorem lin_eval (i : Var v) (l : Fin D) (y : K) :
    ((family ok hz power three e cap).factor (.inl (i,l))).eval y = (1 - y / (s.a i * phase ζ l)) ^ e i l := by
  change ((line (s.a i * phase ζ l)) ^ e i l).eval y = _
  rw [eval_pow, line_eval (mul_ne_zero (ok.nz i) (phase_ne hz l))]

theorem lin_log {y : K} {i : Var v} (h : y ^ D ≠ s.a i ^ D) (l : Fin D) :
    c.val (((family ok hz power three e cap).factor (.inl (i,l))).eval y) = c.val (1 - y / (s.a i * phase ζ l)) := by
  rw [lin_eval, c.odd_pow (diff_ne hz (ok.nz i) h l) (cap i l).1]

theorem nonzero {y : K} (h : ∀ i, y ^ D ≠ s.a i ^ D) : (family ok hz power three e cap).poly.eval y ≠ 0 := by
  rw [Family.poly, eval_prod]
  apply prod_ne_zero_iff.mpr
  rintro (⟨i, l⟩ | j) _
  · rw [lin_eval]
    exact pow_ne_zero _ (diff_ne hz (ok.nz i) (h i) l)
  · simp only [Family.factor, Family.base, Family.exponent, pow_one]
    exact (family ok hz power three e cap).aux_nonzero j y

theorem even (k : Var v) (j : Fin D) : c.val ((family ok hz power three e cap).poly.eval (s.x k * phase ζ j)) = 0 := by
  have h (i : Var v) : (s.x k * phase ζ j) ^ D ≠ s.a i ^ D := by
    rw [mul_pow, phase_pow hz, mul_one]
    exact ok.avoid k i
  have hn := nonzero ok hz power three e cap h
  rw [Family.poly, eval_prod] at hn ⊢
  rw [c.product _ _ (prod_ne_zero_iff.mp hn), Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine Eq.trans ?_ (ok.parity k)
  congr 1
  · apply sum_congr rfl
    intro i _
    simp only [lin_log ok hz power three e cap (h i)]
    exact sum_rot hz c (ok.nz i) (ok.avoid k i) j
  · apply sum_congr rfl
    intro i _
    rw [aux_eval, mul_pow, phase_pow hz, mul_one]
    rfl

theorem trit_eval (j : Fin F.length) (i : Var v) (l : Fin D) :
    t.val (((family ok hz power three e cap).factor (.inl (i,l))).eval (phase ζ (Fin.castLE len j))) =
      (s.table ζ c t e len).trit j i l := by
  have h : phase ζ (Fin.castLE len j) ^ D ≠ s.a i ^ D := by
    rw [phase_pow hz]
    exact Ne.symm (ok.outside i)
  rw [lin_eval, t.pow (diff_ne hz (ok.nz i) h l), phase_quotient hz]
  rfl

variable [Fintype K]

include ok hz power three len in
theorem assemble_spec : ∃ o : LocalData F D K,
    o.d.a = s.point ζ ∧ o.d.u = s.u ∧
    o.d.e = Function.uncurry (exponents F (s.values ζ t)) ∧
    o.B = univ.image (fun i : Slot v D => s.x i.1 * phase ζ i.2) ∧
    o.C = univ.image (fun i : Fin F.length => phase ζ (Fin.castLE len i)) := by
  obtain ⟨h, hd⟩ := power
  have nz (i : Var v) : ∑ j : ZMod D, s.values ζ t i j ≠ 0 :=
    (mass hz t (ok.nz i) (ok.outside i)).trans_ne (ok.mass i)
  let w := exponents F (s.values ζ t (D := D))
  obtain ⟨hw, prog⟩ := exponent_spec F h hd len (s.values ζ t) nz
  let d := family ok hz ⟨h, hd⟩ three w hw
  let T := s.table ζ c t w len
  have rank : T.Ranks := ranks ok hz w len prog
  let ctrl (k : Var v) (j : Fin D) := s.x k * phase ζ j
  let cl (j : Fin F.length) := phase ζ (Fin.castLE len j)
  have hc (k : Var v) (j : Fin D) (i : Var v) :
      ctrl k j ^ D ≠ s.a i ^ D := by
    rw [show ctrl k j = _ from rfl, mul_pow, phase_pow hz, mul_one]
    exact ok.avoid k i
  refine ⟨of_coordinates d T c t ctrl cl len rank
    ((phase_inj hz).comp (Fin.castLE_injective len))
    (fun k j => nonzero ok hz ⟨h, hd⟩ three w hw (hc k j))
    (even ok hz ⟨h, hd⟩ three w hw)
    (fun k j i l => lin_log ok hz ⟨h, hd⟩ three w hw (hc k j i) l)
    ?_ ?_ ?_ ?_ (trit_eval ok hz ⟨h, hd⟩ three w hw len) ?_, rfl, rfl, rfl, rfl, rfl⟩
  · intro k j i
    unfold d ctrl
    rw [aux_eval, mul_pow, phase_pow hz, mul_one]
    rfl
  · intro i l j hji
    have ne : s.a i ^ D ≠ s.a j ^ D := fun he => hji (ok.distinct he).symm
    have hne : d.a (i,l) ^ D ≠ s.a j ^ D := by
      change (s.a i * phase ζ l) ^ D ≠ _
      rw [mul_pow, phase_pow hz, mul_one]
      exact ne
    refine Eq.trans ?_ (sum_rot hz c (ok.nz j) ne l)
    exact sum_congr rfl fun m _ => lin_log ok hz ⟨h, hd⟩ three w hw hne m
  · intro i l j
    change c.val ((d.factor (.inr j)).eval (s.a i * phase ζ l)) = _
    unfold d
    rw [aux_eval, mul_pow, phase_pow hz, mul_one]
    rfl
  · intro j
    apply nonzero
    intro i
    rw [show cl j = _ from rfl, phase_pow hz]
    exact Ne.symm (ok.outside i)
  · intro j i
    unfold d cl
    rw [aux_eval, phase_pow hz, mul_one, ok.invisible]

include ok hz power three len in
theorem assemble : Nonempty (LocalData F D K) := by
  obtain ⟨o, _⟩ := assemble_spec ok hz power three len
  exact ⟨o⟩

end Sites
end Andreev
