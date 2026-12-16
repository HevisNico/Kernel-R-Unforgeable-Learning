module

public import AndreevControlSearch

/-! # Numerical certificates for the first worked example

These are direct checks of the displayed arithmetic and normalized
factorization for system A. The example is below the sufficient field
threshold used in the general reduction.
-/

@[expose] public section
namespace Andreev.Example
open Polynomial

theorem prime : Nat.Prime 65521 := by
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide, fun m lo hi => ?_⟩
  have small : Nat.sqrt 65521 < 256 := Nat.sqrt_lt.mpr (by decide)
  have test : ∀ a b : Fin 16, ¬ (16*a.val + b.val + 2) ∣ 65521 := by decide
  let a : Fin 16 := ⟨(m-2) / 16, by omega⟩
  let b : Fin 16 := ⟨(m-2) % 16, by omega⟩
  have he : 16*a.val + b.val + 2 = m := by dsimp [a, b]; omega
  rw [← he]
  exact test a b

local instance : Fact (Nat.Prime 65521) := ⟨prime⟩

abbrev F := ZMod 65521

theorem divisors {p : ℕ} (hp : p.Prime) (hd : p ∣ 65520) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 13 := by
  rw [show 65520 = 2^4 * (3^2 * (5 * (7 * 13))) by decide] at hd
  simp only [hp.dvd_mul] at hd
  rcases hd with h | h | h | h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).mp (hp.dvd_of_dvd_pow h))
  · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp
      (hp.dvd_of_dvd_pow h)))
  · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h
    omega
  · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp h
    omega
  · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13)).mp h
    omega

theorem powers {p : ℕ} (hp : p.Prime) (hd : p ∣ 65520) :
    (17 : F)^(65520/p) ≠ 1 := by
  rw [← (Generator.power_spec _ _).1]
  rcases divisors hp hd with rfl | rfl | rfl | rfl | rfl <;> decide

theorem generator : IsPrimitiveRoot (17 : F) 65520 := by
  have he : (17 : F)^65520 = 1 := by rw [← (Generator.power_spec _ _).1]; decide
  obtain ⟨k, hk⟩ := orderOf_dvd_of_pow_eq_one he
  have one : k = 1 := by
    by_contra hn
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn
    have div : p ∣ 65520 := hk ▸ dvd_mul_of_dvd_right hd _
    apply powers hp div
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [Nat.dvd_div_iff_mul_dvd div, mul_comm, hk]
    exact Nat.mul_dvd_mul_left _ hd
  rw [one, mul_one] at hk
  exact hk.symm ▸ IsPrimitiveRoot.orderOf (17 : F)

theorem orbit : (17 : F)^21840 = 16673 ∧ IsPrimitiveRoot (16673 : F) 3 := by
  have eq : (17 : F)^21840 = 16673 := by rw [← (Generator.power_spec _ _).1]; decide
  exact ⟨eq, eq ▸ generator.pow (by decide) (by decide : 65520 = 21840 * 3)⟩

/-- The second variable is the reference wire. -/
def first : Triple 1 := ⟨newWire, newWire, refLit⟩

def A : List (Triple 1) := [first, ⟨refLit.flip, newWire, newWire.flip⟩]

def B : List (Triple 1) := [first, ⟨newWire, newWire, refLit.flip⟩]

theorem clauses (x : Bits 1) :
    (Holds A false x ↔ x 0 = true) ∧ ¬Holds B false x := by
  cases h : x 0 <;> simp [A, B, Holds, first, Triple.Pass, NAE, Lit.val, newWire, refLit, Lit.flip, h]

theorem assignments : Nat.card (Solutions A) = 1 ∧ IsEmpty (Solutions B) := by
  refine ⟨Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y => ?_⟩, ⟨⟨fun _ => true,
    (clauses _).1.mpr rfl⟩⟩⟩, ⟨fun y => (clauses y.val).2 y.property⟩⟩
  apply Subtype.ext
  funext i
  rw [Subsingleton.elim i 0]
  exact ((clauses x.val).1.mp x.property).trans ((clauses y.val).1.mp y.property).symm

theorem parameters :
    65521 % 12 = 1 ∧ (65521 + 3) / 4 = 16381 ∧
      (65521 - 2*16362 - 126)^2 > 125^2 * 65521 ∧ 2 * 65521 / 3 = 85 + 43595 := by
  decide

def delta : Fin 4 → Fin 6 → ZMod 2 :=
  ![![0,0,0,1,0,1], ![0,0,0,1,1,0], ![1,1,0,0,0,0], ![0,1,1,0,0,0]]

def completion : Fin 4 → Fin 4 → ZMod 2 :=
  ![![0,1,0,1], ![1,1,1,1], ![0,0,0,1], ![1,0,0,1]]

theorem rank_four {n : ℕ} (a : Fin 4 → Fin n → ZMod 2)
    (test : ∀ w x y z : ZMod 2,
      (∀ j, w * a 0 j + (x * a 1 j + (y * a 2 j + z * a 3 j)) = 0) →
      w = 0 ∧ x = 0 ∧ y = 0 ∧ z = 0) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range a)) = 4 := by
  have li : LinearIndependent (ZMod 2) a := by
    apply Fintype.linearIndependent_iff.mpr
    intro f h i
    have H := test (f 0) (f 1) (f 2) (f 3) fun j => by
      simpa [Fin.sum_univ_succ, Finset.sum_apply] using congrFun h j
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi with rfl | rfl | rfl | rfl
    · exact H.1
    · exact H.2.1
    · exact H.2.2.1
    · exact H.2.2.2
  rw [finrank_span_eq_card li, Fintype.card_fin]

theorem ranks :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range delta)) = 4 ∧
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range completion)) = 4 :=
  ⟨rank_four delta (by decide), rank_four completion (by decide)⟩

noncomputable section

def U : F[X] :=
  binomial 43681 1 * binomial 59963 1 ^ 5 * binomial 27398 1 ^ 3 *
    binomial 21 3 * binomial 40 3 * binomial 48 3 * binomial 51 3

def V : F[X] := binomial 32761 1 ^ 3 * binomial 57184 1 * binomial 41097 1

theorem normalized {a c : F} (h : a * c = 1) : binomial c 1 = line a := by
  have e := inv_eq_of_mul_eq_one_right h
  rw [binomial, pow_one, line, e, map_neg, neg_mul, mul_sub, ← map_mul, mul_comm c, h, map_one]
  ring

theorem factors :
    U = line 3 * line (3*16673) ^ 5 * line (3*16673^2) ^ 3 *
      binomial 21 3 * binomial 40 3 * binomial 48 3 * binomial 51 3 ∧
    V = line 2 ^ 3 * line (2*16673) * line (2*16673^2) := by
  rw [U, V, normalized (by decide : (3 : F) * 43681 = 1),
    normalized (by decide : (3*16673 : F) * 59963 = 1),
    normalized (by decide : (3*16673^2 : F) * 27398 = 1),
    normalized (by decide : (2 : F) * 32761 = 1),
    normalized (by decide : (2*16673 : F) * 57184 = 1),
    normalized (by decide : (2*16673^2 : F) * 41097 = 1)]
  exact ⟨rfl, rfl⟩

def pair : Pair (U*V) := ⟨U, V, rfl, by simp [U, binomial], by simp [V, binomial]⟩

def Degree (f : F[X]) (d : ℕ) := f ≠ 0 ∧ f.natDegree = d

theorem Degree.mul {f g : F[X]} {a b : ℕ} (hf : Degree f a) (hg : Degree g b) :
    Degree (f*g) (a+b) :=
  ⟨mul_ne_zero hf.1 hg.1, by rw [natDegree_mul hf.1 hg.1, hf.2, hg.2]⟩

theorem Degree.pow {f : F[X]} {a : ℕ} (hf : Degree f a) (b : ℕ) :
    Degree (f^b) (b*a) :=
  ⟨pow_ne_zero _ hf.1, by rw [natDegree_pow, hf.2]⟩

theorem factor_degree (c : F) (e : ℕ) (hc : c ≠ 0) (he : 0 < e) :
    Degree (binomial c e) e := by
  have h : (C c * X^e).natDegree = e := by rw [natDegree_C_mul hc, natDegree_X_pow]
  have deg : (binomial c e).natDegree = e := by
    rw [binomial, natDegree_sub_eq_right_of_natDegree_lt (by rw [h, natDegree_one]; exact he), h]
  exact ⟨fun hz => by rw [hz, natDegree_zero] at deg; omega, deg⟩

theorem degrees : Degree U 21 ∧ Degree V 5 := by
  have single (c : F) (h : c ≠ 0) := factor_degree c 1 h (by decide)
  have cubic (c : F) (h : c ≠ 0) := factor_degree c 3 h (by decide)
  have left := ((single 43681 (by decide)).mul ((single 59963 (by decide)).pow 5)).mul
    ((single 27398 (by decide)).pow 3)
  have mid := (left.mul (cubic 21 (by decide))).mul (cubic 40 (by decide))
  exact ⟨(mid.mul (cubic 48 (by decide))).mul (cubic 51 (by decide)),
    (((single 32761 (by decide)).pow 3).mul (single 57184 (by decide))).mul (single 41097 (by decide))⟩

theorem graph_degree : (U*V).natDegree = 26 ∧ pair.graph.natDegree = 42 := by
  obtain ⟨hu, hv⟩ := degrees
  refine ⟨(hu.mul hv).2, ?_⟩
  have h : V.natDegree < U.natDegree := by rw [hu.2, hv.2]; decide
  rw [Pair.graph, natDegree_pow, Pair.halfDiff, natDegree_C_mul (inv_ne_zero (by decide : (2 : F) ≠ 0))]
  change 2 * (U - V).natDegree = 42
  rw [natDegree_sub_eq_left_of_natDegree_lt h, hu.2]

theorem points : pair.graph.eval 1 = 50912 ∧ pair.graph.eval 16673 = 44695 := by
  have inv : (2 : F)⁻¹ = 32761 := inv_eq_of_mul_eq_one_right (by decide)
  simp only [Pair.graph, Pair.halfDiff, pair, U, V, binomial, eval_pow, eval_mul, eval_C,
    eval_sub, eval_X, eval_one, inv]
  decide

theorem exponent {x : F} (h : x ≠ 0) : x^65520 = 1 := by
  have hg : IsPrimitiveRoot (17 : F) (Fintype.card F - 1) := by
    rw [ZMod.card]
    exact generator
  have he := (Generator.log_spec hg h).2
  rw [← he, ← pow_mul, mul_comm, pow_mul, generator.pow_eq_one, one_pow]

theorem cubic_nonzero {u : F} (h : (Generator.power u 21840).1 ≠ 1) (x : F) :
    (binomial u 3).eval x ≠ 0 := by
  rw [binomial, eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X]
  intro hz
  have he := (sub_eq_zero.mp hz).symm
  have hx : x ≠ 0 := fun h0 => by simp [h0] at he
  apply h
  have e := congrArg (fun y : F => y^21840) he
  rw [(Generator.power_spec _ _).1]
  simpa only [mul_pow, ← pow_mul, show 3 * 21840 = 65520 by decide, exponent hx,
    mul_one, one_pow] using e

theorem clause {u v : F} (hv : v ≠ 0)
    (test : (Generator.power u 21840).1 ≠ 0 ∧
      (Generator.power u 21840).1 ≠ (Generator.power v 21840).1) : Clause u v := by
  simp only [Generator.power_spec] at test
  rintro ⟨y, hy⟩
  have eq := (div_eq_iff hv).mp hy
  have hn : y ≠ 0 := by
    intro he
    apply test.1
    simp [eq, he]
  apply test.2
  rw [eq, mul_pow, ← pow_mul, show 3 * 21840 = 65520 by decide, exponent hn, one_mul]

def controls : Finset F := {4, 1171, 64346, 5, 17844, 47672}
def clausesAt : Finset F := {1, 16673}

theorem roots {x : F} (hx : x ∈ zeros (U * V)) :
    x = 3 ∨ x = 50019 ∨ x = 15499 ∨ x = 2 ∨ x = 33346 ∨ x = 32173 := by
  have hz : (U*V).eval x = 0 := by simpa only [zeros, Finset.mem_filter, Finset.mem_univ, true_and] using hx
  rw [factors.1, factors.2, show (3*16673 : F) = 50019 by decide,
    show (3*16673^2 : F) = 15499 by decide, show (2*16673 : F) = 33346 by decide,
    show (2*16673^2 : F) = 32173 by decide] at hz
  have lin (a : F) (ha : a ≠ 0) : (line a).eval x = 0 ↔ x = a := by
    rw [line_eval ha, sub_eq_zero, eq_comm, div_eq_one_iff_eq ha]
  simp only [eval_mul, eval_pow, mul_eq_zero, pow_eq_zero_iff (by decide : 3 ≠ 0),
    pow_eq_zero_iff (by decide : 5 ≠ 0),
    cubic_nonzero (u := 21) (by decide), cubic_nonzero (u := 40) (by decide),
    cubic_nonzero (u := 48) (by decide), cubic_nonzero (u := 51) (by decide),
    lin 3 (by decide), lin 50019 (by decide), lin 15499 (by decide),
    lin 2 (by decide), lin 33346 (by decide), lin 32173 (by decide), or_false, or_assoc] at hz
  exact hz

def leftValue (x : F) :=
  (1-43681*x) * (1-59963*x)^5 * (1-27398*x)^3 *
    (1-21*x^3) * (1-40*x^3) * (1-48*x^3) * (1-51*x^3)

def rightValue (x : F) :=
  (1-32761*x)^3 * (1-57184*x) * (1-41097*x)

theorem values (x : F) :
    pair.u.eval x = leftValue x ∧ pair.v.eval x = rightValue x := by
  simp only [pair, U, V, binomial, eval_pow, eval_mul, eval_C, eval_sub, eval_X, eval_one,
    pow_one, leftValue, rightValue, and_self]

theorem passes_controls : checkOn pair controls Control := by
  intro x hx
  rw [(values x).1, (values x).2]
  simp only [controls, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨12739, by decide⟩, ⟨31982, by decide⟩⟩
  · exact ⟨⟨14511, by decide⟩, ⟨19994, by decide⟩⟩
  · exact ⟨⟨7677, by decide⟩, ⟨16880, by decide⟩⟩
  · exact ⟨⟨15723, by decide⟩, ⟨14803, by decide⟩⟩
  · exact ⟨⟨5295, by decide⟩, ⟨21832, by decide⟩⟩
  · exact ⟨⟨22777, by decide⟩, ⟨720, by decide⟩⟩

theorem passes_roots : checkOn pair (zeros (U * V)) Root := by
  intro x hx
  rw [(values x).1, (values x).2]
  rcases roots hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨by decide, by decide, 25519, by decide⟩
  · exact Or.inl ⟨by decide, by decide, 30778, by decide⟩
  · exact Or.inl ⟨by decide, by decide, 16813, by decide⟩
  · exact Or.inr ⟨by decide, by decide, 7376, by decide⟩
  · exact Or.inr ⟨by decide, by decide, 27976, by decide⟩
  · exact Or.inr ⟨by decide, by decide, 10522, by decide⟩

theorem passes_clauses : checkOn pair clausesAt Clause := by
  intro x hx
  rw [(values x).1, (values x).2]
  simp only [clausesAt, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> apply clause <;> decide

/-- Admissibility at all field positions follows from the factorization
and the exceptional-row certificates. -/
theorem witness : Meets (initial (U*V) controls clausesAt) pair.graph := by
  have two : (2 : F) ≠ 0 := by decide
  have minus := minus_one_square two (by rw [ZMod.card])
  exact (initial_iff two minus controls clausesAt pair).mpr
    ⟨passes_controls, passes_roots, passes_clauses⟩

theorem extend {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (two : (2 : ZMod p) ≠ 0)
    (minus : Sq (-1 : ZMod p)) {P : (ZMod p)[X]} {S : Finset (ZMod p)}
    {R : Rows (ZMod p)} (layout : Layout P R S) :
    ∃ Y : Rows (ZMod p), Uniform p Y ∧ ∀ x, R x ⊆ Y x := by
  have room (x : ZMod p) : ∃ T : Finset (ZMod p), R x ⊆ T ∧ T.card = (p+3)/4 := by
    obtain ⟨_, lo, _⟩ := available two minus (by rw [ZMod.card]; exact hp) layout
      (Finset.subset_univ _) (Finset.subset_univ _) (by simp) x
    rw [quota, ZMod.card] at lo
    obtain ⟨T, sub, _, card⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ _) lo
      (by rw [Finset.card_univ, ZMod.card]; omega)
    exact ⟨T, sub, card⟩
  choose Y sub count using room
  exact ⟨Y, count, sub⟩

/-- Every enlargement of the initial lists still contains the displayed
polynomial. In particular, one can reach the required list size. -/
theorem equal_rows :
    ∃ Y : Rows F, Uniform 65521 Y ∧ (∀ x, initial (U*V) controls clausesAt x ⊆ Y x) ∧
      pair.graph.natDegree < 127 ∧ Meets Y pair.graph := by
  have two : (2 : F) ≠ 0 := by decide
  have minus := minus_one_square two (by rw [ZMod.card])
  have layout := initial_layout two minus (U*V) controls clausesAt
  obtain ⟨Y, count, sub⟩ := extend (p := 65521) (by decide) two minus layout
  exact ⟨Y, count, sub, by rw [graph_degree.2]; decide, fun x => sub x (witness x)⟩

end
end Andreev.Example
