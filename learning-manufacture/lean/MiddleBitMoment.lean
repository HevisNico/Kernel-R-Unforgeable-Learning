module

public import MiddleBitKernel

/-! Exact second moment for an arbitrary set of free digits. The window
length is 2^r, so the resolution k in the paper equals n-r. -/
@[expose] public section
noncomputable section
namespace MiddleBit
open Finset
open scoped BigOperators Classical

variable {n r e : ℕ} {d : Word}

/-- Uniform on the valuation-e stratum when b is uniform and e < n. -/
def mult (e : ℕ) (b : G n) : G n := (2*b+1)*2^e

def density (r : ℕ) (d : Word) (Y z : G n) : ℚ :=
  𝔼 x ∈ d.powerset, K r (z - Y*(num x : G n))

def variance (r : ℕ) (d : Word) (Y : G n) : ℚ :=
  𝔼 z : G n, (density r d Y z - 1)^2

def err (n r e : ℕ) (d : Word) : ℚ := 2^(n-r+e) / 2^d.card

theorem density_nn (r : ℕ) (d : Word) (Y z : G n) : 0 ≤ density r d Y z :=
  by unfold density; exact expect_nonneg fun _ _ => K_nn _ _

theorem density_mean (hr : r ≤ n) (d : Word) (Y : G n) :
    (𝔼 z : G n, density r d Y z) = 1 := by
  unfold density
  rw [expect_comm]
  simp_rw [sub_eq_add_neg,shift_avg (K r),K_mean hr]
  exact expect_const d.powerset_nonempty _

theorem variance_eq (hr : r ≤ n) (d : Word) (Y : G n) :
    variance r d Y = (𝔼 z : G n, (density r d Y z)^2) - 1 := by
  unfold variance
  simp_rw [show ∀ x : ℚ, (x-1)^2 = x^2 - 2*x + 1 from fun x => by ring,
    expect_add_distrib,expect_sub_distrib,← mul_expect,density_mean hr,Fintype.expect_const]
  ring

private theorem fixed_pair (hr : r < n) (e a c : ℕ) :
    (𝔼 b : G n, 𝔼 z : G n, K r (z-mult e b*(a : G n)) * K r (z-mult e b*(c : G n))) =
      2^(n-r) * flag (a % 2^(n-e) = c % 2^(n-e)) +
        (1 - flag (a % 2^(r-e) = c % 2^(r-e))) := by
  let h : G n := 2^e * (a:G n) - 2^e * (c:G n)
  have he : h = 0 ↔ a % 2^(n-e) = c % 2^(n-e) := sub_eq_zero.trans (scaled_eq _ _ _ _)
  have hd : down hr.le h = 0 ↔ a % 2^(r-e) = c % 2^(r-e) := by
    unfold h
    rw [map_sub,map_mul,map_mul,map_pow,map_ofNat,map_natCast,map_natCast,sub_eq_zero,scaled_eq]
  rw [← he,← hd,← kernel_pair hr]
  refine expect_congr rfl fun b _ => ?_
  refine Fintype.expect_equiv (Equiv.addRight (-(mult e b*(a : G n)))) _ _ fun z => ?_
  change _ = K r (z+ -(mult e b*(a : G n))) * K r (z+ -(mult e b*(a : G n))+(2*b+1)*h)
  congr 2
  · rw [sub_eq_add_neg]
  · unfold mult h
    ring

private theorem expanded (hr : r < n) (e : ℕ) (d : Word) :
    (𝔼 b : G n, 𝔼 z : G n, (density r d (mult e b) z)^2) =
      2^(n-r) * (1 / 2^(d ∩ range (n-e)).card) +
        (1 - 1 / 2^(d ∩ range (r-e)).card) := by
  let F := fun (x y : Word) (b z : G n) =>
    K r (z-mult e b*(num x : G n)) * K r (z-mult e b*(num y : G n))
  have hs (b : G n) : (𝔼 z : G n, (density r d (mult e b) z)^2) =
      𝔼 x ∈ d.powerset, 𝔼 y ∈ d.powerset, 𝔼 z : G n, F x y b z := by
    unfold density F
    simp_rw [sq,expect_mul_expect]
    rw [expect_comm]
    exact expect_congr rfl fun x _ => expect_comm _ _ _
  simp_rw [hs]
  rw [expect_comm]
  refine (expect_congr rfl (g := fun _ => 2^(n-r) * (1 / 2^(d ∩ range (n-e)).card : ℚ) +
    (1 - 1 / 2^(d ∩ range (r-e)).card)) ?_).trans (expect_const d.powerset_nonempty _)
  intro x hx
  rw [expect_comm]
  unfold F
  simp_rw [fixed_pair hr,expect_add_distrib,← mul_expect,expect_sub_distrib,
    agree (mem_powerset.mp hx),expect_const d.powerset_nonempty]

/-- Exact variance identity, including the term from forced agreement
below the smoothing scale. No restriction on the geometry of d is needed. -/
theorem second_moment (hr : r < n) (e : ℕ) (d : Word) :
    (𝔼 b : G n, variance r d (mult e b)) =
      2^(n-r) / 2^(d ∩ range (n-e)).card - 1 / 2^(d ∩ range (r-e)).card := by
  simp_rw [variance_eq hr.le,expect_sub_distrib,Fintype.expect_const,expanded hr]
  ring

theorem variance_bound (hr : r < n) (e : ℕ) (hd : d ⊆ range n) :
    (𝔼 b : G n, variance r d (mult e b)) ≤ err n r e d := by
  have hc : d.card ≤ (d ∩ range (n-e)).card + e := by
    have hu := card_union_add_card_inter d (range (n-e))
    have hb := card_le_card (union_subset hd (range_mono (Nat.sub_le n e)))
    rw [card_range] at hb hu
    omega
  rw [second_moment hr]
  apply le_trans (sub_le_self _ (by positivity))
  unfold err
  rw [div_le_div_iff₀ (by positivity) (by positivity),← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end MiddleBit
