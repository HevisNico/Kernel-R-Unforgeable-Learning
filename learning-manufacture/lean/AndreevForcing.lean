module

public import AndreevPairs
public import Mathlib.Tactic.Linarith

/-! # Forcing polynomial squares from a bound on the exceptional rows

The quadratic character sum is p minus twice the number of nonsquares
minus the number of zeros. Squaring its absolute value keeps the external
character bound and all subsequent estimates in natural numbers.
-/

@[expose] public section
noncomputable section
namespace Andreev
open Polynomial Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K] {g : K[X]} {t : ℕ}

def bad (g : K[X]) : Finset K := univ.filter fun x => ¬Sq (g.eval x)
def zeros (g : K[X]) : Finset K := univ.filter fun x => g.eval x = 0

def deviation (g : K[X]) : ℕ :=
  let w := 2 * (bad g).card + (zeros g).card
  (Fintype.card K - w) + (w - Fintype.card K)

def ScalarSquare (g : K[X]) : Prop :=
  ∃ (a : K) (H : K[X]), g = C a * H ^ 2

/-- The coarse quadratic estimate with a factor of 136, used only
for polynomials which are not scalar multiples of squares. -/
def QuadraticBound (K : Type) [Field K] [Fintype K] : Prop :=
  ∀ g : K[X], ¬ScalarSquare g →
    deviation g ^ 2 ≤ (136 * g.natDegree) ^ 2 * Fintype.card K

theorem zeros_le (hg : g ≠ 0) : (zeros g).card ≤ g.natDegree := by
  have sub : zeros g ⊆ g.roots.toFinset := by
    intro x hx
    exact Multiset.mem_toFinset.mpr ((mem_roots hg).mpr (mem_filter.mp hx).2)
  exact (card_le_card sub).trans (g.roots.toFinset_card_le.trans g.card_roots')

theorem deviation_lt {k : ℕ} (bound : QuadraticBound K)
    (size : (k * (136 * t)) ^ 2 < Fintype.card K) (hd : g.natDegree < t)
    (h : ¬ScalarSquare g) : k * deviation g < Fintype.card K := by
  have hpos : 0 < Fintype.card K := by omega
  apply Nat.mul_self_lt_mul_self_iff.mp
  rw [← sq, mul_pow]
  calc
    _ ≤ k ^ 2 * ((136 * g.natDegree) ^ 2 * Fintype.card K) :=
      Nat.mul_le_mul_left _ (bound g h)
    _ = (k * (136 * g.natDegree)) ^ 2 * Fintype.card K := by ring
    _ ≤ (k * (136 * t)) ^ 2 * Fintype.card K :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _)
    _ < _ := Nat.mul_lt_mul_of_pos_right size hpos

theorem few_bad (bound : QuadraticBound K) (size : (8 * (136 * t)) ^ 2 < Fintype.card K)
    (hd : g.natDegree < t) (h : ¬ScalarSquare g) :
    16 * (bad g).card < 9 * Fintype.card K := by
  have e := deviation_lt bound size hd h
  unfold deviation at e
  dsimp only at e
  omega

omit [Fintype K] in
theorem scalar_square_of_value (h : ScalarSquare g) {x : K} (hn : g.eval x ≠ 0)
    (hs : Sq (g.eval x)) : Sq g := by
  obtain ⟨a, H, rfl⟩ := h
  obtain ⟨b, hb⟩ := hs
  rw [eval_mul, eval_C, eval_pow] at hn hb
  have he : a = (b / H.eval x) ^ 2 := by
    rw [div_pow, eq_div_iff (right_ne_zero_of_mul hn)]
    exact hb
  exact ⟨C (b / H.eval x) * H, by rw [mul_pow, ← map_pow, ← he]⟩

theorem force_of_deviation (bound : QuadraticBound K) {k : ℕ}
    (size : (k * (136 * t)) ^ 2 < Fintype.card K) (hd : g.natDegree < t)
    (space : (bad g).card + g.natDegree < Fintype.card K)
    (margin : Fintype.card K + k * (2 * (bad g).card + g.natDegree) ≤
      k * Fintype.card K) : Sq g := by
  by_cases hg : g = 0
  · exact ⟨0, by simp [hg]⟩
  have hz := zeros_le hg
  have hs : ScalarSquare g := by
    by_contra h
    have e := deviation_lt bound size hd h
    have hm : Fintype.card K ≤ k * deviation g := by
      have hw : Fintype.card K ≤ (2 * (bad g).card + g.natDegree) + deviation g := by
        unfold deviation
        dsimp only
        omega
      have hmul := Nat.mul_le_mul_left k hw
      rw [mul_add] at hmul
      omega
    exact (not_lt_of_ge hm) e
  have small : (bad g ∪ zeros g).card < (univ : Finset K).card := by
    rw [card_univ]
    exact (card_union_le _ _).trans_lt (by omega)
  obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_card_lt_card small
  simp [bad, zeros] at hx
  exact scalar_square_of_value hs hx.2 hx.1

omit [Field K] in
theorem degree_slack (size : (8 * (136 * t)) ^ 2 < Fintype.card K) :
    64 * t < Fintype.card K := by
  have := (Nat.le_self_pow (by decide : 2 ≠ 0) (8 * (136 * t))).trans_lt size
  omega

theorem force_square (bound : QuadraticBound K)
    (size : (8 * (136 * t)) ^ 2 < Fintype.card K) (hd : g.natDegree < t)
    (rare : 3 * (bad g).card < Fintype.card K) : Sq g := by
  have := degree_slack size
  exact force_of_deviation bound size hd (by omega) (by omega)

theorem force_everywhere (bound : QuadraticBound K)
    (size : (3 * (136 * t)) ^ 2 < Fintype.card K) (hd : g.natDegree < t)
    (all : ∀ x, Sq (g.eval x)) : Sq g := by
  have hb : bad g = ∅ := by ext x; simp [bad, all]
  have h := (Nat.le_self_pow (by decide : 2 ≠ 0) (3 * (136 * t))).trans_lt size
  apply force_of_deviation bound size hd <;> rw [hb, card_empty] <;> omega

end Andreev
