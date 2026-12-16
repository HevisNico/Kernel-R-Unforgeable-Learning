module

public import AndreevRankTests
public import AndreevPreferred
public import AndreevCosets

/-! # Choosing the auxiliary binomials of Section 6

Each search imposes two ternary conditions and one binary linear form.
After full column rank has been attained an arbitrary nonzero form can
be retained. The candidate count still lets us avoid every previous
choice. The mixed Fourier estimate is one way of supplying each new
parameter. The main reduction uses the cubic substitution instead.
-/

@[expose] public section
noncomputable section
namespace Andreev
open Finset Submodule Module
open scoped Classical

variable {K : Type} [Field K] {v D : ℕ}

structure Roots (v D : ℕ) (t : Coord K 3) where
  a : Var v → K
  nz : ∀ i, a i ≠ 0
  distinct : Function.Injective fun i => a i ^ D
  outside : ∀ i, a i ^ D ≠ 1
  mass : ∀ i, t.val (1 - (a i)⁻¹ ^ D) ≠ 0

namespace Roots
variable {t : Coord K 3} (r : Roots v D t) (c : Coord K 2)

abbrev Column (v : ℕ) := Var v → ZMod 2
abbrev Form (v : ℕ) := Column v →ₗ[ZMod 2] ZMod 2

def columnOf (D : ℕ) (a : Var v → K) (c : Coord K 2) (u : K) : Column v :=
  fun i => c.val (1 - u * a i ^ D)

def column := columnOf D r.a c

def residual (f : Form v) (u : K) : Search.Modes 1 2 :=
  (fun _ => f (r.column c u) - 1, Fin.cons (t.val u - 1) (fun _ => t.val (1-u)))

def valid (t : Coord K 3) (u : K) := (∀ y : K, y ^ 3 ≠ u) ∧ t.val (1-u) = 0

def space (S : Finset K) := span (ZMod 2) (r.column c '' (S : Set K))

structure Parameters (r : Roots v D t) (c : Coord K 2) where
  u : Aux v → K
  inj : Function.Injective u
  good : ∀ i, valid t (u i)
  full : span (ZMod 2) (Set.range (r.column c ∘ u)) = ⊤

def Parameters.slots (v : ℕ) : Fin (2 * (v+1)) ≃ Aux v :=
  (finCongr (two_mul (v+1))).trans
    (finSumFinEquiv.symm.trans (Equiv.sumCongr (finSuccEquiv v) (finSuccEquiv v)))

def Fresh : Prop := ∀ (S : Finset K), S.card < 2 * (v+1) → ∀ f : Form v, f ≠ 0 →
  ∃ u, u ∉ S ∧ valid t u ∧ f (r.column c u) ≠ 0

section
variable [Fintype K]

theorem exists_roots [DecidableEq K] (t : Coord K 3) {xs : List K} (cover : ∀ x, x ∈ xs)
    (three : 3 ∣ D) (div : D ∣ Fintype.card K - 1)
    (size : modulus (v+1) D < Fintype.card K) :
    ∃ r : Roots v D t, r.a = Cubic.bases v D xs t.val := by
  obtain ⟨hn, hd, ho, hm⟩ := Cubic.representatives t cover three div size
  exact ⟨⟨_, hn, hd, ho, hm⟩, rfl⟩

def exclude := insert 0 (insert 1 (univ.image fun i => (r.a i ^ D)⁻¹))
def domain := (univ : Finset K) \ r.exclude

def Estimate : Prop := ∀ f : Form v, f ≠ 0 →
  Search.ModeBound r.domain (r.residual c f) (3 * (v+1) * D * ((Fintype.card K).sqrt + 1))

theorem excluded (hd : 3 ≤ D) : Fintype.card K - r.domain.card ≤ 3 * (v+1) * D := by
  have he : (univ.image fun i => (r.a i ^ D)⁻¹).card ≤ v+1 := card_image_le.trans (by simp [Var])
  have hs : r.exclude.card ≤ v+1+1+1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
      (Nat.add_le_add_right he 1)) 1)
  have := Nat.mul_le_mul_left (3 * (v+1)) hd
  rw [domain, card_sdiff_of_subset (subset_univ _), card_univ]
  omega

variable (hd : 3 ≤ D) (size : modulus (v+1) D < Fintype.card K) (est : r.Estimate c)
include hd size est

theorem fresh (S : Finset K) (small : S.card < 2 * (v+1)) (f : Form v) (nf : f ≠ 0) :
    ∃ u, u ∉ S ∧ valid t u ∧ f (r.column c u) ≠ 0 := by
  have modes : Search.count 1 2 ≤ 6 * D := by unfold Search.count; omega
  have hits := Search.candidates (Nat.succ_pos v) hd size modes (r.excluded hd)
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide))) (est f nf)
  have outside : ¬ Search.hits r.domain (r.residual c f) ⊆ S := by
    intro sub
    have high := hits.trans_le (card_le_card sub)
    exact (not_lt_of_ge ((Nat.le_mul_of_pos_right _ (by omega : 0 < D)).trans high.le)) small
  obtain ⟨u, hu, new⟩ := not_subset.mp outside
  obtain ⟨mem, h⟩ := mem_filter.mp hu
  have hn : u ≠ 0 := fun e => (mem_sdiff.mp mem).2 (e ▸ mem_insert_self _ _)
  have ht : t.val u - 1 = 0 := by simpa [residual] using congrFun (congrArg Prod.snd h) 0
  have hf : f (r.column c u) - 1 = 0 := congrFun (congrArg Prod.fst h) 0
  refine ⟨u, new, ⟨?_, ?_⟩, ?_⟩
  · intro y e
    exact one_ne_zero ((sub_eq_zero.mp ht).symm.trans ((t.kernel hn).mpr ⟨y, e.symm⟩))
  · simpa [residual] using congrFun (congrArg Prod.snd h) (0 : Fin 1).succ
  · rw [sub_eq_zero.mp hf]
    exact one_ne_zero

theorem fresh_of_estimate : r.Fresh c := r.fresh c hd size est

end

def Stage (k : ℕ) (S : Finset K) : Prop :=
  S.card = k ∧ (∀ u ∈ S, valid t u) ∧ min k (v+1) ≤ finrank (ZMod 2) (r.space c S)

variable [DecidableEq K]

def validTest (t : Coord K 3) (u : K) :=
  decide (u ≠ 0 ∧ t.val u ≠ 0 ∧ t.val (1-u) = 0)

def firstClass (t : Coord K 3) (u : K) :=
  decide (u ≠ 0 ∧ t.val u = 1 ∧ t.val (1-u) = 0)

theorem valid_iff (u : K) : validTest t u = true ↔ valid t u := by
  rw [validTest, decide_eq_true_eq, valid]
  constructor
  · rintro ⟨nz, nc, good⟩
    exact ⟨fun y he => nc ((t.kernel nz).mpr ⟨y, he.symm⟩), good⟩
  · rintro ⟨nc, good⟩
    have nz : u ≠ 0 := fun h => nc 0 (by rw [h]; simp)
    exact ⟨nz, fun h => by obtain ⟨y, he⟩ := (t.kernel nz).mp h; exact nc y he.symm, good⟩

def testOf (D : ℕ) (a : Var v → K) (c : Coord K 2) (t : Coord K 3)
    (xs : List K) (k : ℕ) (S : Finset K) : Bool × ℕ :=
  let m := Elimination.measure (finSuccEquiv v).symm xs S [] (columnOf D a c)
  let ok := (Elimination.select xs S).all (validTest t)
  (decide (S.card = k) && ok && decide (min k (v+1) ≤ m.1), m.2)

def test := testOf D r.a c t

def auxiliaries (D : ℕ) (xs : List K) (a : Var v → K) (c : Coord K 2) (t : Coord K 3) :=
  let s := Scan.preferred (firstClass t) (testOf D a c t xs) (2 * (v+1)) xs
  Ordered.enumerate (Parameters.slots v).symm xs s.1

variable {xs : List K} (cover : ∀ x, x ∈ xs)
include cover

theorem test_spec (k : ℕ) (S : Finset K) :
    ((r.test c xs k S).1 = true ↔ r.Stage c k S) ∧
    (r.test c xs k S).2 ≤ Elimination.cost S.card (v+1) := by
  have h := Elimination.measure_empty (finSuccEquiv v).symm cover S (columnOf D r.a c)
  refine ⟨?_, h.2⟩
  simp only [test, testOf, Bool.and_eq_true, decide_eq_true_eq, Elimination.all_iff cover, valid_iff,
    h.1, Stage, space, and_assoc]
  rfl

variable (supply : r.Fresh c)
include supply

theorem counted (k : ℕ) (hk : k ≤ 2 * (v+1)) :
    let res := Scan.preferred (firstClass t) (r.test c xs) k xs
    r.Stage c k res.1 ∧ res.2.1 ≤ (k+1) * xs.length ∧
      res.2.2 ≤ (k+1) * xs.length * Elimination.cost k (v+1) := by
  refine Scan.preferred_spec (firstClass t) (r.test c xs) (r.Stage c)
    (fun j s => (r.test_spec c cover j s).1) (fun _ _ h => h.1)
    (B := Elimination.cost k (v+1)) ?_ xs cover ?_ ?_
  · intro j hj S hs
    exact (r.test_spec c cover j S).2.trans (Elimination.cost_mono (hs.trans hj) _)
  · exact ⟨card_empty, by simp, by simp⟩
  · intro j hj S prev
    obtain ⟨he, good, rank⟩ := prev
    have step : ∃ f : Form v, f ≠ 0 ∧
        (r.space c S ≠ ⊤ → r.space c S ≤ LinearMap.ker f) := by
      by_cases h : r.space c S = ⊤
      · refine ⟨LinearMap.proj none, ?_, fun h' => (h' h).elim⟩
        intro hz
        have h1 := LinearMap.congr_fun hz (fun _ => 1)
        exact one_ne_zero h1
      obtain ⟨f, nf, kill⟩ := exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
      exact ⟨f, nf, fun _ => kill⟩
    obtain ⟨f, nf, kill⟩ := step
    obtain ⟨x, nx, gx, fx⟩ := supply S (by omega) f nf
    refine ⟨x, by rw [card_insert_of_notMem nx, he], ?_, ?_⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl | old
      · exact gx
      exact good u old
    have eq : r.space c (insert x S) = r.space c S ⊔ (ZMod 2) ∙ r.column c x := by
      rw [space, space, coe_insert, Set.image_insert_eq, span_insert, sup_comm]
    rw [eq]
    by_cases h : r.space c S = ⊤
    · rw [h, top_sup_eq, finrank_top, finrank_pi]
      simp [Var]
    have out : r.column c x ∉ r.space c S := fun hu => fx (LinearMap.mem_ker.mp (kill h hu))
    rw [Rank.gain out]
    omega

theorem auxiliary : ∃ b : r.Parameters c, b.u = auxiliaries D xs r.a c t := by
  let S := (Scan.preferred (firstClass t) (r.test c xs) (2 * (v+1)) xs).1
  obtain ⟨he, good, rank⟩ : r.Stage c (2 * (v+1)) S :=
    (r.counted c cover supply (2 * (v+1)) le_rfl).1
  have full : r.space c S = ⊤ := by
    apply eq_top_of_finrank_eq
    refine le_antisymm (finrank_le _) ?_
    rw [finrank_pi]
    simp only [Var, Fintype.card_option, Fintype.card_fin]
    omega
  let u := Ordered.enumerate (Parameters.slots v).symm xs S
  obtain ⟨inj, range⟩ := Ordered.enumerate_spec (Parameters.slots v).symm cover S he
  have mem (i : Aux v) : u i ∈ S := by
    change u i ∈ (S : Set K)
    rw [← range]
    exact ⟨i, rfl⟩
  refine ⟨⟨u, inj, fun i => good _ (mem i), ?_⟩, rfl⟩
  rw [Set.range_comp, range]
  exact full

end Roots
end Andreev
