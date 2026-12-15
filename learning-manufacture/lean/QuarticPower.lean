module

public import QuarticCount
public import PowerBias

/-! Simultaneous rank for the two-word powering construction. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Quartic
open scoped BigOperators Classical
variable {n q k t : ℕ}

abbrev Index (n : ℕ) := Fin n × Fin n × Fin n × Fin n

def exponent (a : Index n) : ℕ :=
  a.1.val*n^3 + a.2.1.val*n^2 + a.2.2.1.val*n + a.2.2.2.val

def pack (a : Index n) : Fin (n*(n*(n*n))) :=
  finProdFinEquiv (a.1,finProdFinEquiv (a.2.1,finProdFinEquiv a.2.2))

theorem pack_val (a : Index n) : (pack a).val = exponent a := by
  simp only [pack,finProdFinEquiv_apply_val,exponent]
  ring

theorem distinct : Function.Injective (exponent (n := n)) := by
  intro a b h
  have eq : pack a = pack b := Fin.ext (by rw [pack_val,pack_val,h])
  simpa only [pack,Equiv.apply_eq_iff_eq,Prod.mk.injEq,← Prod.ext_iff] using eq

theorem degree_bound (a : Index n) : exponent a ≤ n^4 := by
  rw [← pack_val]
  exact (pack a).isLt.le.trans_eq (by ring)

variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra F K]
  (e : K ≃ₗ[F] (Fin q → F)) {χ : AddChar F ℂ}

abbrev Seed (F : Type) (q : ℕ) := (Fin q → F) × (Fin q → F)

def tensor (n : ℕ) (s : Seed F q) : Tensor (Fin n) F :=
  Power.coeffs e exponent s

def errorRate (n q p : ℕ) : ℝ := ((n^4 : ℕ) : ℝ) / (p:ℝ)^q

theorem tensor_bias (hχ : χ ≠ 0) (n : ℕ) :
    Sampling.Fooled χ (tensor e n) (errorRate n q (Fintype.card F)) := by
  have h := Power.fooled e hχ (exponent (n := n)) distinct degree_bound
  rw [Fintype.card_fin] at h
  exact h

def failureRate (n p k t : ℕ) : ℝ :=
  ((n.choose (4*k) ^ 4 * p ^ (2*(4*k)) : ℕ) : ℝ) * (4 / (p:ℝ)^(2*k*t))

theorem power_failure (hχ : χ ≠ 0) (hn : 4*k ≤ n) (ht : t ≤ 2*k)
    (tiny : errorRate n q (Fintype.card F) ≤ ((Fintype.card F:ℝ)^(4*k*t))⁻¹) :
    prob (fun s => ¬ Strong (tensor e n s) k) ≤ failureRate n (Fintype.card F) k t := by
  have pos : 0 ≤ errorRate n q (Fintype.card F) := by unfold errorRate; positivity
  have count := restriction_count (I := Fin n) (F := F) (k := k) (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin] at count
  exact (strong_failure hχ (tensor_bias e hχ n) pos ht tiny).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) (by positivity))

theorem simultaneous (hχ : χ ≠ 0) (n : ℕ) (sizes : Finset ℕ) (tests : ℕ → ℕ)
    (hn : ∀ k ∈ sizes, 4*k ≤ n) (ht : ∀ k ∈ sizes, tests k ≤ 2*k)
    (tiny : ∀ k ∈ sizes, errorRate n q (Fintype.card F) ≤
      ((Fintype.card F:ℝ)^(4*k*tests k))⁻¹) :
    prob (fun s => ¬ ∀ k ∈ sizes, Strong (tensor e n s) k) ≤
      ∑ k ∈ sizes, failureRate n (Fintype.card F) k (tests k) := by
  have cover' (s : Seed F q) (h : ¬ ∀ k ∈ sizes, Strong (tensor e n s) k) :
      ∃ k : ↥sizes, ¬ Strong (tensor e n s) k.val := by
    push Not at h
    obtain ⟨k,hk,h⟩ := h
    exact ⟨⟨k,hk⟩,h⟩
  refine (Sampling.union_bound _ (fun k : ↥sizes => fun s =>
    ¬ Strong (tensor e n s) k.val) cover').trans ?_
  rw [← Finset.sum_attach sizes]
  exact Finset.sum_le_sum fun (k : ↥sizes) _ => power_failure e hχ (hn _ k.property)
    (ht _ k.property) (tiny _ k.property)

theorem exists_strong (hχ : χ ≠ 0) (n : ℕ) (sizes : Finset ℕ) (tests : ℕ → ℕ)
    (hn : ∀ k ∈ sizes, 4*k ≤ n) (ht : ∀ k ∈ sizes, tests k ≤ 2*k)
    (tiny : ∀ k ∈ sizes, errorRate n q (Fintype.card F) ≤
      ((Fintype.card F:ℝ)^(4*k*tests k))⁻¹)
    (budget : (∑ k ∈ sizes, failureRate n (Fintype.card F) k (tests k)) < 1) :
    ∃ s, ∀ k ∈ sizes, Strong (tensor e n s) k := by
  by_contra h
  have bad (s : Seed F q) : ¬ ∀ k ∈ sizes, Strong (tensor e n s) k := fun g => h ⟨s,g⟩
  have t := (simultaneous e hχ n sizes tests hn ht tiny).trans_lt budget
  rw [Sampling.indicator] at t
  simp [bad] at t

end ProbeBounds.Quartic
