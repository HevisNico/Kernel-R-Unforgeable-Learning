module

public import ArithGate

/-! Adaptive polynomial interrogation with free retention of the entire
transcript. The paid program and its output can depend on that transcript. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open ProbeBounds.Time

variable {I Q : Type} [Fintype I] [DecidableEq I] [Fintype Q] {a r B m k : ℕ}
  {ε v : ℝ} {f : (I → F) → ℝ}

/-- The question at stage i depends only on the preceding replies. -/
structure Preliminary (I : Type) (a : ℕ) where
  ask : (Fin a → F) → Fin a → (I → F) → F
  degree : ∀ y i, DegreeAtMost Four (ask y i)
  past : ∀ y z i, (∀ j, j < i → y j = z j) → ask y i = ask z i
  run : (I → F) → Fin a → F
  reply : ∀ x i, ask (run x) i x = run x i

variable (D : Preliminary I a)

omit [Fintype I] [DecidableEq I] in
theorem Preliminary.path (x : I → F) (y : Fin a → F) :
    (∀ i ∈ univ, D.ask y i x = y i) ↔ y = D.run x := by
  constructor
  · intro h
    funext i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      rw [← h i (mem_univ _),D.past y (D.run x) i ih,D.reply]
  rintro rfl i _
  exact D.reply x i

theorem Preliminary.leaf (hard : Twisted m f ε) (y : Fin a → F) :
    Tests m (fun x => ind (y = D.run x) * f x) ε := by
  simp_rw [← D.path]
  exact (hard.filter (D.ask y) (D.degree y) y univ).test

variable (P : (Fin a → F) → Program I F Q) (out : (Fin a → F) → Q → ℝ)

theorem Preliminary.records (unit : ∀ y q, |out y q| ≤ 1) (hard : Twisted m f ε)
    (c : Fin r → Bool) :
    |𝔼 x, f x * retained (P (D.run x)) (out (D.run x)) B m c x| ≤
      (2:ℝ)^a*((Fintype.card Q:ℝ)^r * ε) := by
  let G := fun (y : Fin a → F) x =>
    ind (y = D.run x) * f x * retained (P y) (out y) B m c x
  have he (x) : f x * retained (P (D.run x)) (out (D.run x)) B m c x = ∑ y, G y x := by
    rw [sum_eq_single (D.run x)]
    · simp [G,ind]
    · intro y _ h
      simp [G,ind,h]
    simp
  simp_rw [he,← Exposure.sum_avg]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    fun y _ => Arithmetic.records (P y) (out y) (unit y) (D.leaf hard y) (B := B) c).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,ZMod.card,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_ofNat]

end Arithmetic
