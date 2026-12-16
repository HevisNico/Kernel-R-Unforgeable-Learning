module

public import AndreevReduction

/-! # Canonical coefficient certificates, Sections 1 and 3

Each coefficient is a word of ceiling log₂ p bits, interpreted as an
unsigned integer. The verifier rejects unused codes even when reducing
them modulo the prime would give an admissible polynomial.
-/

@[expose] public section
namespace Andreev
open Polynomial Finset

variable {K : Type} [Field K] {t p : ℕ}

noncomputable def polyOf (c : Fin t → K) : K[X] := ∑ i, C (c i) * X ^ i.val

theorem polyOf_coeff (c : Fin t → K) (j : Fin t) : (polyOf c).coeff j.val = c j := by
  simp only [polyOf, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj,
    sum_ite_eq, mem_univ, ↓reduceIte]

theorem polyOf_small (ht : 0 < t) (c : Fin t → K) : (polyOf c).natDegree < t := by
  apply lt_of_le_of_lt (b := t - 1) _ (by omega)
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow i.val).le.trans (by omega))

theorem polyOf_recover (f : K[X]) (h : f.natDegree < t) :
    polyOf (fun i : Fin t => f.coeff i.val) = f := by
  ext n
  by_cases hn : n < t
  · exact polyOf_coeff _ ⟨n, hn⟩
  have ht : 0 < t := by omega
  rw [coeff_eq_zero_of_natDegree_lt ((polyOf_small ht _).trans_le (le_of_not_gt hn)),
    coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < n)]

def horner (x : K) : {t : ℕ} → (Fin t → K) → K
  | 0, _ => 0
  | _ + 1, c => c 0 + x * horner x (Fin.tail c)

theorem horner_eq (x : K) (c : Fin t → K) : horner x c = (polyOf c).eval x := by
  simp only [polyOf, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  induction t with
  | zero => simp [horner]
  | succ t ih =>
    rw [horner, ih, Fin.sum_univ_succ, mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, Fin.tail]
    congr 1
    exact sum_congr rfl fun i _ => by ring

/-- All field elements are tested, including zero. -/
abbrev Matrix (p : ℕ) := ZMod p → ZMod p → Bool

abbrev Words (t p : ℕ) := Fin t → Fin (2 ^ Nat.clog 2 p)

variable [Fact p.Prime]

def marked (Y : Matrix p) : Rows (ZMod p) := fun x => univ.filter fun y => Y x y = true

def decode (w : Words t p) (j : Fin t) : ZMod p := (w j).val

def verify (Y : Matrix p) (w : Words t p) : Bool :=
  decide (∀ i, (w i).val < p) &&
    decide (∀ x : ZMod p, Y x (horner x (decode w)) = true)

theorem verify_iff (Y : Matrix p) (w : Words t p) :
    verify Y w = true ↔ (∀ i, (w i).val < p) ∧ Meets (marked Y) (polyOf (decode w)) := by
  simp [verify, Meets, marked, horner_eq]

def encode (c : Fin t → ZMod p) : Words t p := fun i =>
  ⟨(c i).val, (ZMod.val_lt _).trans_le (Nat.le_pow_clog (by decide : 1 < 2) p)⟩

theorem decode_encode (c : Fin t → ZMod p) : decode (encode c) = c := by
  funext i
  exact ZMod.natCast_zmod_val _

theorem encode_decode (w : Words t p) (h : ∀ i, (w i).val < p) : encode (decode w) = w := by
  funext i
  apply Fin.ext
  exact (ZMod.val_natCast p (w i).val).trans (Nat.mod_eq_of_lt (h i))

/-- The bijection concerns bit strings in range, including the all-zero
vector. Leading zero coefficients do not create multiple encodings. -/
noncomputable def certificateEquiv (ht : 0 < t) (Y : Matrix p) :
    {w : Words t p // verify Y w = true} ≃ Witness t (marked Y) where
  toFun w := ⟨polyOf (decode w.val), polyOf_small ht _, ((verify_iff _ _).mp w.property).2⟩
  invFun f := ⟨encode (fun i : Fin t => f.val.coeff i.val), by
    rw [verify_iff, decode_encode, polyOf_recover f.val f.property.1]
    exact ⟨fun _ => ZMod.val_lt _, f.property.2⟩⟩
  left_inv w := by
    apply Subtype.ext
    change encode (fun i : Fin t => (polyOf (decode w.val)).coeff i.val) = w.val
    simp only [polyOf_coeff]
    exact encode_decode _ ((verify_iff Y _).mp w.property).1
  right_inv f := by
    apply Subtype.ext
    change polyOf (decode (encode (fun i : Fin t => f.val.coeff i.val))) = f.val
    rw [decode_encode, polyOf_recover f.val f.property.1]

def matrixOf (A : Rows (ZMod p)) : Matrix p := fun x y => decide (y ∈ A x)

theorem marked_matrixOf (A : Rows (ZMod p)) : marked (matrixOf A) = A := by
  funext x
  ext y
  simp [matrixOf, marked]

theorem certificate_count (ht : 0 < t) (A : Rows (ZMod p)) :
    Nat.card {w : Words t p // verify (matrixOf A) w = true} = Nat.card (Witness t A) := by
  simpa only [marked_matrixOf] using Nat.card_congr (certificateEquiv ht (matrixOf A))

/-- In the dimension range of the paper a full table of evaluations
determines at most one polynomial. -/
theorem evaluation_injective (ht : t ≤ p) (A : Rows (ZMod p)) :
    Function.Injective (fun w : Witness t A => fun x => w.val.eval x) := by
  intro f g h
  apply Subtype.ext
  apply eq_of_natDegree_lt_card_of_eval_eq f.val g.val Function.injective_id (congrFun h)
  rw [ZMod.card]
  exact (max_lt f.property.1 g.property.1).trans_le ht

omit [Fact p.Prime] in
theorem certificate_size (ht : t ≤ p) :
    Nat.card (Words t p) = 2 ^ (t * Nat.clog 2 p) ∧ t * Nat.clog 2 p ≤ p ^ 2 := by
  constructor
  · rw [Words, Nat.card_fun, Nat.card_fin, Nat.card_fin, mul_comm, Nat.pow_mul]
  · rw [sq]
    exact Nat.mul_le_mul ht (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le)

/-- Count one field multiplication and addition at each recursive Horner
step. This count excludes bit-level costs of the field operations. -/
def counted (x : K) : {t : ℕ} → (Fin t → K) → K × ℕ
  | 0, _ => (0, 0)
  | _ + 1, c =>
    let r := counted x (Fin.tail c)
    (c 0 + x * r.1, r.2 + 1)

theorem counted_eq (x : K) (c : Fin t → K) : counted x c = (horner x c, t) := by
  induction t with
  | zero => rfl
  | succ t ih => simp [counted, horner, ih]

theorem horner_steps (ht : t ≤ p) (w : Words t p) :
    (∑ x : ZMod p, (counted x (decode w)).2) ≤ p ^ 2 := by
  simp only [counted_eq, sum_const, card_univ, ZMod.card, smul_eq_mul, sq]
  exact Nat.mul_le_mul_left _ ht

end Andreev
