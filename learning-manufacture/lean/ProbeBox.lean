module

public import ProbeMoments

/-! A weighted four-corner inequality for complex matrices. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Quartic
open scoped BigOperators ComplexConjugate

variable {X Y : Type} [Fintype X] [Fintype Y]

def pair (K : X → Y → ℂ) (i k : X) (j : Y) := K i j * conj (K k j)

def box (K : X → Y → ℂ) := 𝔼 i, 𝔼 k, ‖𝔼 j, pair K i k j‖^2

theorem box_expand (K : X → Y → ℂ) :
    (box K : ℂ) = 𝔼 i, 𝔼 k, 𝔼 j, 𝔼 l, pair K i k j * conj (pair K i k l) := by
  simp_rw [box,cast_avg,square]

theorem row_expand (K : X → Y → ℂ) (u : X → ℂ) :
    (↑(𝔼 j, ‖𝔼 i, u i * K i j‖^2) : ℂ) =
    𝔼 i, 𝔼 k, (u i * conj (u k)) * 𝔼 j, pair K i k j := by
  simp_rw [cast_avg,square]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun i _ => ?_
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun k _ => ?_
  rw [Finset.mul_expect]
  refine Finset.expect_congr rfl fun j _ => ?_
  simp only [pair,map_mul]
  ring

theorem row_bound (K : X → Y → ℂ) (u : X → ℂ) :
    (𝔼 j, ‖𝔼 i, u i * K i j‖^2)^2 ≤ (𝔼 i, ‖u i‖^2)^2 * box K := by
  have t := cauchy (fun p : X × X => u p.1 * conj (u p.2))
    (fun p => 𝔼 j, pair K p.1 p.2 j)
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_product,
    Finset.expect_product,← row_expand,Complex.norm_real,Real.norm_eq_abs,sq_abs] at t
  simp only [norm_mul,RCLike.norm_conj,mul_pow,← Finset.mul_expect,
    ← Finset.expect_mul,← sq] at t
  exact t

theorem weighted_box (K : X → Y → ℂ) (u : X → ℂ) (v : Y → ℂ) :
    ‖𝔼 i, 𝔼 j, (u i * v j) * K i j‖^4 ≤
      (𝔼 j, ‖v j‖^2)^2 * ((𝔼 i, ‖u i‖^2)^2 * box K) := by
  have e : (𝔼 i, 𝔼 j, (u i * v j) * K i j) = 𝔼 j, v j * (𝔼 i, u i * K i j) := by
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun j _ => ?_
    rw [Finset.mul_expect]
    exact Finset.expect_congr rfl fun i _ => by ring
  rw [e,show 4 = 2*2 from rfl,pow_mul]
  have h := pow_le_pow_left₀ (sq_nonneg _) (cauchy v (fun j => 𝔼 i, u i * K i j)) 2
  rw [mul_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_left (row_bound K u) (sq_nonneg _))

theorem fourth [Nonempty X] (g : X → ℂ) :
    ‖𝔼 x, g x‖^4 ≤ 𝔼 x, ‖g x‖^4 := by
  simp_rw [show 4 = 2*2 from rfl,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) (jensen g) 2).trans ?_
  have h := jensen (fun x => (↑(‖g x‖^2) : ℂ))
  rw [← cast_avg] at h
  simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using h

end ProbeBounds.Quartic
