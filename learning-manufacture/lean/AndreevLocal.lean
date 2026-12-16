module

public import AndreevLists

/-! # Local symbol tests, Sections 4 and 9

For a fixed product the symbol determines the two factors up to exchange
and simultaneous negation. The tests below can therefore be evaluated
without access to the global factorization.
-/

@[expose] public section
noncomputable section
namespace Andreev
open Polynomial Finset
open scoped Classical

variable {K : Type} [Field K] {u v a b : K}

def symbol (u v : K) := ((2 : K)⁻¹ * (u - v)) ^ 2

theorem symbol_eval {P : K[X]} (q : Pair P) (x : K) :
    q.graph.eval x = symbol (q.u.eval x) (q.v.eval x) := by
  simp [Pair.graph, Pair.halfDiff, symbol]

theorem symbol_swap (u v : K) : symbol u v = symbol v u := by unfold symbol; ring

private theorem restore (h₂ : (2 : K) ≠ 0) (plus : a + b = u + v)
    (minus : a - b = u - v) : a = u ∧ b = v := by
  constructor
  · apply mul_left_cancel₀ h₂
    calc
      _ = (a + b) + (a - b) := by ring
      _ = _ := by rw [plus, minus]; ring
  · apply mul_left_cancel₀ h₂
    calc
      _ = (a + b) - (a - b) := by ring
      _ = _ := by rw [plus, minus]; ring

theorem symbol_fibre (h₂ : (2 : K) ≠ 0) (prod : a * b = u * v)
    (eq : symbol a b = symbol u v) :
    (a = u ∧ b = v) ∨ (a = v ∧ b = u) ∨ (a = -u ∧ b = -v) ∨ (a = -v ∧ b = -u) := by
  have diff : (a - b) ^ 2 = (u - v) ^ 2 := by
    rw [symbol, symbol, mul_pow, mul_pow] at eq
    exact mul_left_cancel₀ (pow_ne_zero 2 (inv_ne_zero h₂)) eq
  have add : (a + b) ^ 2 = (u + v) ^ 2 := by
    calc
      _ = (a - b) ^ 2 + 4 * (a * b) := by ring
      _ = _ := by rw [diff, prod]; ring
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ add with hs | hs <;>
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ diff with hd | hd
  · exact Or.inl (restore h₂ hs hd)
  · exact Or.inr (Or.inl (restore h₂ (by rw [hs, add_comm]) (by rw [hd, neg_sub])))
  · exact Or.inr (Or.inr (Or.inr (restore h₂ (by rw [hs]; ring) (by rw [hd]; ring))))
  · exact Or.inr (Or.inr (Or.inl (restore h₂ (by rw [hs]; ring) (by rw [hd]; ring))))

def Cube (x : K) := ∃ y : K, x = y ^ 3
def Control (u v : K) := Sq u ∧ Sq v
def Clause (u v : K) := ¬Cube (u / v)

def observed (test : K → K → Prop) (c y : K) :=
  ∃ a b, a * b = c ∧ symbol a b = y ∧ test a b

theorem observe_iff (h₂ : (2 : K) ≠ 0) {test : K → K → Prop}
    (swap : ∀ a b, test a b → test b a) (neg : ∀ a b, test a b → test (-a) (-b)) :
    observed test (u * v) (symbol u v) ↔ test u v := by
  refine ⟨?_, fun h => ⟨u, v, rfl, rfl, h⟩⟩
  rintro ⟨a, b, hp, he, ht⟩
  rcases symbol_fibre h₂ hp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ht
  · exact swap _ _ ht
  · simpa using neg _ _ ht
  · simpa using swap _ _ (neg _ _ ht)

theorem observe_control (h₂ : (2 : K) ≠ 0) (hm : Sq (-1 : K)) :
    observed Control (u * v) (symbol u v) ↔ Control u v :=
  observe_iff h₂ (fun _ _ h => ⟨h.2, h.1⟩) (fun _ _ h => ⟨sq_neg hm h.1, sq_neg hm h.2⟩)

theorem observe_clause (h₂ : (2 : K) ≠ 0) :
    observed Clause (u * v) (symbol u v) ↔ Clause u v := by
  apply observe_iff h₂
  · rintro a b h ⟨x, hx⟩
    exact h ⟨x⁻¹, by rw [inv_pow, ← hx, inv_div]⟩
  · intro a b h
    simpa [Clause] using h

variable [Fintype K]

def survivors (K : Type) [Field K] [Fintype K] := (single (0 : K)).erase 0

def rootSymbols (K : Type) [Field K] [Fintype K] :=
  (survivors K).image (fun a => symbol a 0)

theorem mem_survivors : a ∈ survivors K ↔ a ≠ 0 ∧ Sq a := by simp [survivors]

theorem no_zero_root (h₂ : (2 : K) ≠ 0) : (0 : K) ∉ rootSymbols K := by
  intro h
  obtain ⟨x, hx, e⟩ := mem_image.mp h
  have hn := (mem_survivors.mp hx).1
  apply pow_ne_zero 2 (mul_ne_zero (inv_ne_zero h₂) hn)
  simpa only [symbol, sub_zero] using e

theorem root_iff (h₂ : (2 : K) ≠ 0) (hm : Sq (-1 : K)) (prod : u * v = 0) :
    symbol u v ∈ rootSymbols K ↔ (u = 0 ∧ v ≠ 0 ∧ Sq v) ∨ (v = 0 ∧ u ≠ 0 ∧ Sq u) := by
  constructor
  · intro h
    obtain ⟨x, hx, e⟩ := mem_image.mp h
    obtain ⟨hn, hs⟩ := mem_survivors.mp hx
    rcases symbol_fibre h₂ (prod.trans (mul_zero x).symm) e.symm with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, hn, hs⟩
    · exact Or.inl ⟨rfl, hn, hs⟩
    · exact Or.inr ⟨neg_zero, neg_ne_zero.mpr hn, sq_neg hm hs⟩
    · exact Or.inl ⟨neg_zero, neg_ne_zero.mpr hn, sq_neg hm hs⟩
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · rw [symbol_swap]
      exact mem_image_of_mem _ (mem_survivors.mpr h)
    · exact mem_image_of_mem _ (mem_survivors.mpr h)

theorem root_count (h₂ : (2 : K) ≠ 0) (hm : Sq (-1 : K)) :
    4 * (rootSymbols K).card = Fintype.card K - 1 := by
  let f (x : K) := symbol x 0
  have map : Set.MapsTo f ↑(survivors K) ↑(rootSymbols K) := fun _ h => mem_image_of_mem _ h
  have n (y : K) (hy : y ∈ rootSymbols K) :
      ((survivors K).filter fun a => f a = y).card = 2 := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨hn, hs⟩ := mem_survivors.mp hx
    have e : ((survivors K).filter fun a => f a = symbol x 0) = {x, -x} := by
      ext a
      rw [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨_, he⟩
        simp only [f, symbol, sub_zero, mul_pow] at he
        exact eq_or_eq_neg_of_sq_eq_sq _ _ (mul_left_cancel₀ (pow_ne_zero _ (inv_ne_zero h₂)) he)
      · rintro (rfl | rfl)
        · exact ⟨hx, rfl⟩
        · exact ⟨mem_survivors.mpr ⟨neg_ne_zero.mpr hn, sq_neg hm hs⟩, by simp [f, symbol]⟩
    rw [e, card_pair (ne_neg h₂ hn)]
  have he := (card_eq_sum_card_fiberwise map).trans (sum_const_nat n)
  have hc : (survivors K).card + 1 = (single (0 : K)).card :=
    card_erase_add_one (by simp [sq_zero])
  have := single_count h₂ 0
  omega

end Andreev
