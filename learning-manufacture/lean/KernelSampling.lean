module

public import ProbeRank
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Count injective maps into a kernel by encoding each failed injection
together with an arbitrary vector. No infinite product is needed. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Sampling
open scoped Classical
variable {F E V Y : Type} [Field F] [Fintype F]
  [AddCommGroup E] [Module F E] [Fintype E]
  [AddCommGroup V] [Module F V] [Fintype V]
  [AddCommGroup Y] [Module F Y] [Fintype Y]

scoped instance maps : Fintype (E →ₗ[F] V) :=
  Fintype.ofInjective DFunLike.coe DFunLike.coe_injective

abbrev Good (F E V : Type) [Field F] [AddCommGroup E] [Module F E]
    [AddCommGroup V] [Module F V] := {L : E →ₗ[F] V // Function.Injective L}

omit [Fintype F] in
theorem count_bad :
    Fintype.card {L : E →ₗ[F] V // ¬ Function.Injective L} * Fintype.card V ≤
    Fintype.card E * Fintype.card (E →ₗ[F] V) := by
  let Bad := {L : E →ₗ[F] V // ¬ Function.Injective L}
  have witness (L : Bad) : ∃ x : E, x ≠ 0 ∧ L.val x = 0 := by
    obtain ⟨a,b,e,h⟩ := Function.not_injective_iff.mp L.property
    exact ⟨a-b,sub_ne_zero.mpr h,by rw [map_sub,e,sub_self]⟩
  choose x hx he using witness
  have aux (z : E) : ∃ l : E →ₗ[F] F, z ≠ 0 → l z = 1 := by
    by_cases h : z = 0
    · exact ⟨0,fun hn => (hn h).elim⟩
    obtain ⟨l,e⟩ := Module.Projective.exists_dual_eq_one F h
    exact ⟨l,fun _ => e⟩
  choose l hl using aux
  let enc : Bad × V → E × (E →ₗ[F] V) := fun p =>
    (x p.1,p.1.val + (l (x p.1)).smulRight p.2)
  have inj : Function.Injective enc := by
    rintro ⟨L,u⟩ ⟨M,v⟩ eq
    obtain ⟨e,g⟩ := Prod.mk.inj eq
    change x L = x M at e
    change L.val + (l (x L)).smulRight u = M.val + (l (x M)).smulRight v at g
    have r := DFunLike.congr_fun g (x L)
    simp only [LinearMap.add_apply,LinearMap.smulRight_apply,he,show L.val (x M) = 0 by rw [← e,he],e,
      hl _ (hx M),one_smul,zero_add] at r
    rw [e,r] at g
    exact Prod.ext (Subtype.ext (add_right_cancel g)) r
  simpa only [Fintype.card_prod] using Fintype.card_le_of_injective enc inj

theorem maps_card :
    Fintype.card (E →ₗ[F] V) = Fintype.card V ^ Module.finrank F E := by
  rw [Module.card_eq_pow_finrank (K := F) (V := E →ₗ[F] V),
    Module.finrank_linearMap,Module.card_eq_pow_finrank (K := F) (V := V),
    ← pow_mul,mul_comm]

omit [Fintype F] in
theorem half (h : 2 * Fintype.card E ≤ Fintype.card V) :
    Fintype.card (E →ₗ[F] V) ≤ 2 * Fintype.card (Good F E V) := by
  have t := count_bad (F := F) (E := E) (V := V)
  have s := (Nat.mul_le_mul_left _ h).trans t
  rw [← mul_assoc,mul_comm _ (Fintype.card E)] at s
  have l := Nat.le_of_mul_le_mul_left s Fintype.card_pos
  rw [Fintype.card_subtype_compl] at l
  unfold Good
  omega

def pass (Q : V →ₗ[F] Y) (L : E →ₗ[F] V) := Function.Injective L ∧ Q.comp L = 0

omit [Fintype Y] [Fintype F] in
theorem count_pass (Q : V →ₗ[F] Y) {inst : Fintype (Good F E Q.ker)} :
    @Fintype.card (Good F E Q.ker) inst ≤ Fintype.card {L : E →ₗ[F] V // pass Q L} := by
  let enc : Good F E Q.ker → {L : E →ₗ[F] V // pass Q L} := fun L =>
    ⟨Q.ker.subtype.comp L.val,Subtype.val_injective.comp L.property,
      LinearMap.ext fun x => (L.val x).property⟩
  apply Fintype.card_le_of_injective enc
  intro L M h
  exact Subtype.ext (LinearMap.ext fun x => Subtype.ext (DFunLike.congr_fun (congrArg
    (fun p => p.val) h) x))

theorem size_of_dim (big : Module.finrank F E < Module.finrank F V) :
    2 * Fintype.card E ≤ Fintype.card V := by
  have two : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rw [Module.card_eq_pow_finrank (K := F) (V := E),
    Module.card_eq_pow_finrank (K := F) (V := V),mul_comm]
  exact (Nat.mul_le_mul_left _ two).trans (by
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) big)

private theorem ratio {p r t v k c : ℕ} (pos : 0 < v) (e : v = p^r*k) (h : k^t ≤ 2*c) :
    1 ≤ 2 * ((p:ℝ)^r)^t * ((c:ℝ) / ↑(v^t)) := by
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul,e,mul_pow,mul_comm (2:ℝ),mul_assoc]
  exact_mod_cast Nat.mul_le_mul_left ((p ^ r) ^ t) h

omit [Fintype Y] in
theorem lower (Q : V →ₗ[F] Y) (big : Module.finrank F E < Module.finrank F Q.ker) :
    1 ≤ 2 * ((Fintype.card F : ℝ) ^ Module.finrank F Q.range) ^ Module.finrank F E *
      prob (pass (E := E) Q) := by
  have size := size_of_dim big
  have t := (half (F := F) (E := E) (V := ↥Q.ker) size).trans
    (Nat.mul_le_mul_left 2 (count_pass (E := E) Q))
  rw [maps_card] at t
  have c : Fintype.card V = Fintype.card F ^ Module.finrank F Q.range * Fintype.card Q.ker := by
    rw [Module.card_eq_pow_finrank (K := F) (V := V),
      Module.card_eq_pow_finrank (K := F) (V := Q.ker),← pow_add,Q.finrank_range_add_finrank_ker]
  rw [prob,maps_card]
  exact ratio Fintype.card_pos c t

end ProbeBounds.Sampling
