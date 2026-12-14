module

public import CoverIndex
public import RandomTriSum

/-! The deterministic part of Theorem A, including the sharper finite
bound on the explicit family for every sufficiently large length. -/
@[expose] public section
namespace GrowingDegree.TriSum
open Cover Filter

theorem explicit_A : ∀ᶠ n : ℕ in atTop, ∀ hn : 5 ≤ n,
    Fools (host n hn) (degree eta n) (2*n*(1/2:ℝ)^degree eta n) ∧
    Fools (host n hn) (degree eta n) (target eta n) := by
  have pos : 0 < eta := by unfold eta; norm_num
  have hd : Tendsto (fun n : ℕ => (n:ℝ)^eta) atTop atTop :=
    (tendsto_rpow_atTop pos).comp tendsto_natCast_atTop_atTop
  filter_upwards [parameters,hybrid_rate pos,hd.eventually (eventually_ge_atTop 2)]
    with n par rate large hn
  have d : 2 ≤ degree eta n := Nat.le_floor (by simpa using large)
  have room := par.2.2.1
  have h := Oriented.explicit_bound (R := height n) (chart hn).separated
    (fun _ => (chart hn).clean (enough_bits n par.2.1)) d (by omega)
  exact ⟨h,fun pin T ht => (h pin T ht).trans (rate.trans (half_le_self (target_pos eta n).le))⟩

theorem explicit_lengths : ∃ N : ℕ, ∀ n ≥ N, ∃ hn : 5 ≤ n,
    Fools (host n hn) (degree eta n) (2*n*(1/2:ℝ)^degree eta n) ∧
    Fools (host n hn) (degree eta n) (target eta n) := by
  apply eventually_atTop.1
  filter_upwards [explicit_A,eventually_ge_atTop 5] with n ok hn
  exact ⟨hn,ok hn⟩

end GrowingDegree.TriSum
