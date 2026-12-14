module

public import ProbeShift

/-! A mixed difference of rank at least 2k gives bias at most p⁻ᵏ.
Both directions may be projections of the same ambient vector space. -/
@[expose] public section
noncomputable section
namespace ProbeBounds
open scoped BigOperators Classical

variable {V F : Type} [AddCommGroup V] [Fintype V] [Field F] [Fintype F] [Module F V]

theorem kernel_prob (L : V →ₗ[F] V →ₗ[F] F) :
    prob (fun u => u ∈ L.ker) = ((Fintype.card F:ℝ) ^ Module.finrank F L.range)⁻¹ := by
  let e : {u // u ∈ L.ker} ≃ ↥L.ker := Equiv.refl _
  rw [prob,Fintype.card_congr e,Module.card_eq_pow_finrank (K := F) (V := ↥L.ker),
    Module.card_eq_pow_finrank (K := F) (V := V),← L.finrank_range_add_finrank_ker,pow_add]
  push_cast
  field_simp

theorem rank_bound (χ : AddChar F ℂ) (hχ : χ ≠ 0) (g : V → F)
    (U W : V →ₗ[F] V) (L : V →ₗ[F] V →ₗ[F] F)
    (constant : ∀ u x w, delta g U u (x+W w) - delta g U u x = L u w)
    {k : ℕ} (rank : 2*k ≤ Module.finrank F L.range) :
    ‖𝔼 x, χ (g x)‖ ≤ ((Fintype.card F:ℝ)^k)⁻¹ := by
  have bound (u : V) :
      ‖𝔼 x, χ (delta g U u x)‖ ≤ if u ∈ L.ker then (1:ℝ) else 0 := by
    split
    · exact (norm_avg _).trans (Finset.expect_le Finset.univ_nonempty
        (fun _ _ => (χ.norm_apply _).le))
    next h =>
      have ne : L u ≠ 0 := mt LinearMap.mem_ker.mpr h
      rw [cancel χ _ hχ (L u) ne W (constant u),norm_zero]
  have low := (shift_bound χ g U).trans (Finset.expect_le_expect (fun u _ => bound u))
  have prob_eq : (𝔼 u, if u ∈ L.ker then (1:ℝ) else 0) = prob (fun u => u ∈ L.ker) := by
    simpa only [mul_one] using real_gate (fun u => u ∈ L.ker) 1
  rw [prob_eq,kernel_prob] at low
  have one : (1:ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
  have e := (pow_le_pow_right₀ one rank)
  have sq : ‖𝔼 x, χ (g x)‖^2 ≤ (((Fintype.card F:ℝ)^k)⁻¹)^2 := by
    rw [inv_pow,← pow_mul,Nat.mul_comm k]
    exact low.trans (by simpa only [one_div] using one_div_le_one_div_of_le (by positivity) e)
  exact le_of_sq_le_sq sq (by positivity)

end ProbeBounds
