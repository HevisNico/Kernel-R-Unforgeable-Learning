module

public import KernelFourier

/-! Double counting the kernel test. Sampling all maps and rejecting
non-injections improves the constant in the stated parameter range. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Sampling
open scoped BigOperators Classical

variable {Ω X : Type} [Fintype Ω] [Fintype X] [Nonempty X]

theorem indicator (P : Ω → Prop) :
    prob P = 𝔼 s, if P s then (1:ℝ) else 0 := by
  rw [real_gate,mul_one]

theorem compare (bad : Ω → Prop) (event : Ω → X → Prop) {a c : ℝ} (pos : 0 ≤ a)
    (lo : ∀ s, bad s → 1 ≤ a * prob (event s))
    (hi : ∀ x, prob (fun s => event s x) ≤ c) : prob bad ≤ a * c := by
  have t : prob bad ≤ 𝔼 s, a * prob (event s) := by
    rw [indicator]
    refine Finset.expect_le_expect fun s _ => ?_
    split
    · exact lo s ‹_›
    unfold prob
    positivity
  refine t.trans ?_
  rw [← Finset.mul_expect]
  apply mul_le_mul_of_nonneg_left _ pos
  simp_rw [indicator]
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun x _ => by rw [← indicator]; exact hi x

variable {F E V Y : Type} [Field F] [Fintype F]
  [AddCommGroup E] [Module F E] [Fintype E]
  [AddCommGroup V] [Module F V] [Fintype V]
  [AddCommGroup Y] [Module F Y] [Fintype Y]
variable {T : Type} [AddCommGroup T] [Module F T] {C : Ω → T} {χ : AddChar F ℂ}
  {ε : ℝ} {r : ℕ}

omit [Fintype Y] in
theorem low_rank (Q : V →ₗ[F] Y) (dim : Module.finrank F V = 2*r)
    (t : Module.finrank F E ≤ r) (bad : Module.finrank F Q.range < r) :
    1 ≤ 2 * ((Fintype.card F : ℝ)^r)^Module.finrank F E * prob (pass (E := E) Q) := by
  have eq := Q.finrank_range_add_finrank_ker
  have l := lower (E := E) Q (by omega)
  have one : (1:ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
  exact l.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ one bad.le) _) (by positivity))
    (by unfold prob; positivity))

private theorem simplify {p : ℝ} (hp : 0 < p) (t : ℕ) (h : ε ≤ (p^(2*r))⁻¹ ^ t) :
    2 * (p^r)^t * (((p^(2*r)) ^ t)⁻¹ + ε) ≤ 4 / p^(r*t) := by
  rw [inv_pow] at h
  refine (mul_le_mul_of_nonneg_left (add_le_add_right h _) (by positivity)).trans ?_
  rw [← pow_mul,← pow_mul,mul_assoc 2 r t,mul_comm 2 (r*t),pow_mul]
  field_simp
  ring_nf
  exact le_rfl

theorem rank_tail [Nonempty Ω] (hχ : χ ≠ 0) (bias : Fooled χ C ε) (pos : 0 ≤ ε)
    {L : T →ₗ[F] (V →ₗ[F] Y)} (onto : Function.Surjective L)
    (dv : Module.finrank F V = 2*r) (dy : Module.finrank F Y = 2*r)
    {t : ℕ} (tr : t ≤ r) (tiny : ε ≤ ((Fintype.card F:ℝ)^(2*r*t))⁻¹) :
    prob (fun s => Module.finrank F (L (C s)).range < r) ≤
      4 / (Fintype.card F:ℝ)^(r*t) := by
  let E' := Fin t → F
  have dt : Module.finrank F E' = t := by rw [Module.finrank_pi,Fintype.card_fin]
  have h := compare (fun s => Module.finrank F (L (C s)).range < r)
    (fun s => pass (E := E') (L (C s))) (by positivity : 0 ≤
      2 * ((Fintype.card F:ℝ)^r)^Module.finrank F E')
    (fun s => low_rank _ dv (dt.le.trans tr)) (upper hχ bias pos onto)
  rw [dt,Module.card_eq_pow_finrank (K := F) (V := Y),dy,Nat.cast_pow] at h
  exact h.trans (simplify (by exact_mod_cast Fintype.card_pos (α := F)) t (by rwa [inv_pow,← pow_mul]))

end ProbeBounds.Sampling
