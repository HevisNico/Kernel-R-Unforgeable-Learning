module

public import ExplicitTriSum
public import AccessProgram

/-! Theorem A of Local generators for polynomials of growing degree.
Both assertions use the same positive exponents and the same predicate.
The arithmetic cost model is defined in AccessModel. -/
@[expose] public section
namespace GrowingDegree
open Filter TriSum Cover Cover.Access
open scoped BigOperators Topology

def listingCost (p : Expr) (n : ℕ) (hn : 5 ≤ n) : ℕ :=
  ∑ k : Fin (2*n), ∑ a : Fin 5, p.cost ⟨n,hn,k,a⟩

theorem listing_bound {p : Expr} {d : ℕ}
    (h : ∀ x : Access.Input, p.cost x ≤ d*(Access.width x.n)^2) (n : ℕ) (hn : 5 ≤ n) :
    listingCost p n hn ≤ 10*d*n*(n+2)^2 := by
  have g : Access.width n ≤ n+2 := Nat.add_le_add_right (Nat.log_le_self 2 n) _
  refine le_trans (b := ∑ _k : Fin (2*n), ∑ _a : Fin 5, d*(n+2)^2)
    (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun a _ =>
      (h ⟨n,hn,k,a⟩).trans (Nat.mul_le_mul_left d (Nat.pow_le_pow_left g 2))) ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  exact le_of_eq (by ring)

/-- Random ordered lists and a directly indexed deterministic family.
One fixed expression computes every position, including at lengths
where some seed positions are unused. -/
theorem theorem_A :
    ∃ η γ : ℝ, 0 < η ∧ 0 < γ ∧
      Tendsto (fun n : ℕ => 𝔼 H : Host n (2*n),
        flag (¬ Fools H (degree η n) (Real.exp (-((n:ℝ)^γ))))) atTop (𝓝 0) ∧
      (∃ N : ℕ, ∀ n ≥ N, ∃ hn : 5 ≤ n,
        Fools (host n hn) (degree η n) (2*n*(1/2:ℝ)^degree η n) ∧
        Fools (host n hn) (degree η n) (Real.exp (-((n:ℝ)^γ)))) ∧
      ∃ p : Expr, ∃ d : ℕ,
        (∀ x : Access.Input, p.eval x = (host x.n x.hn x.row x.slot).val ∧
          p.cost x ≤ d*(Nat.log 2 x.n + 2)^2) ∧
        ∀ n (hn : 5 ≤ n), listingCost p n hn ≤ 10*d*n*(n+2)^2 := by
  obtain ⟨p,d,h⟩ := direct_access
  exact ⟨eta,eta/2,by unfold eta; norm_num,by unfold eta; norm_num,
    random_A,explicit_lengths,p,d,h,listing_bound (fun x => (h x).2)⟩

end GrowingDegree
