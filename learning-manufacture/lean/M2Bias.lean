module

public import M2Product

/-! A linear number of independent scaled products gives exponentially small bias. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Deletion
open Binary Quartic
open scoped BigOperators Classical

variable {q : ℕ} [Fact q.Prime]

variable {n m k : ℕ} {E : Encoder q n}
abbrev Pick (q n : ℕ) := Addr n × (ZMod q)
def term (E : Encoder q n) (p : Pick q n) := p.2 • sample E p.1
def slack : ℝ := 1-density^4

theorem term_bias [NeZero n] (codeE : Code E) : Sampling.Fooled (psi q) (term E) slack := by
  intro L ne
  have a (i : Addr n) :
      (𝔼 b : ZMod q, psi q (L (term E (i,b)))) = ((1-hit (L (sample E i)) : ℝ) : ℂ) := by
    simp only [term,map_smul,smul_eq_mul,scalar]
    by_cases h : L (sample E i) = 0 <;> simp [h,hit]
  rw [← Finset.univ_product_univ,Finset.expect_product]
  simp_rw [a]
  rw [← cast_avg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg,
    Finset.expect_sub_distrib,Fintype.expect_const]
  · exact sub_le_sub_left (test_four codeE L ne) _
  exact Finset.expect_nonneg fun i _ => by unfold hit; split <;> norm_num

def series (E : Encoder q n) (p : Fin m → Pick q n) := ∑ j, term E (p j)

theorem series_bias [NeZero n] (codeE : Code E) (small : slack^k ≤ 1/(q:ℝ)) :
    Sampling.Fooled (psi q) (series (m := k*n) E) (((q:ℝ)^n)⁻¹) := by
  intro L ne
  have h := term_bias codeE L ne
  let f := fun (_ : Fin (k*n)) (p : Pick q n) => psi q (L (term E p))
  simp only [series,map_sum,phase_sum]
  rw [iid f]
  unfold f
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,norm_pow,pow_mul,← inv_pow]
  exact pow_le_pow_left₀ (by positivity)
    ((pow_le_pow_left₀ (norm_nonneg _) h k).trans (by simpa only [one_div] using small)) _

theorem bias_length (q : ℕ) [NeZero q] : ∃ k : ℕ, slack^k ≤ 1/(q:ℝ) := by
  obtain ⟨k,h⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1/(q:ℝ) by have := NeZero.pos q; positivity)
    (show slack < 1 by unfold slack density; norm_num)
  exact ⟨k,h.le⟩

end ProbeBounds.Time.Deletion
