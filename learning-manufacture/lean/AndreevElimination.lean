module

public import AndreevRank

/-! # Counted Gaussian elimination for rank tests

The input rows use an explicit numbering of their coordinates. After
clearing one column, store the new entries before descending to the
remaining rows. The cost counts coordinate tests, divisions, products
and subtractions in the given field.
-/

@[expose] public section
namespace Andreev.Elimination
open Submodule Module

variable {ι K : Type} {n : ℕ} [Field K]

def space (rs : List (ι → K)) : Submodule K (ι → K) :=
  span K {x | x ∈ rs}

theorem cons (x : ι → K) (rs : List (ι → K)) :
    space (x :: rs) = space rs ⊔ K ∙ x := by
  have he : {y | y ∈ x :: rs} = insert x {y | y ∈ rs} := by ext; simp
  rw [space, he, span_insert, sup_comm]
  rfl

theorem member {x : ι → K} {rs : List (ι → K)} (h : x ∈ rs) : x ∈ space rs :=
  subset_span (s := {y | y ∈ rs}) h

theorem append (xs ys : List (ι → K)) : space (xs ++ ys) = space xs ⊔ space ys := by
  have he : {y | y ∈ xs ++ ys} = {y | y ∈ xs} ∪ {y | y ∈ ys} := by ext; simp
  rw [space, he, span_union]
  rfl

theorem map {α : Type} (f : α → ι → K) (xs : List α) :
    space (xs.map f) = span K (f '' {x | x ∈ xs}) := by
  unfold space
  congr 1
  ext
  simp [Set.mem_image]

variable (E : ι ≃ Fin n)

def clearRow (x : ι → K) (i : ι) (y : ι → K) : ι → K :=
  let c := y i / x i
  let a := List.Vector.ofFn fun j : Fin n => y (E.symm j) - c * x (E.symm j)
  fun k => a.get (E k)

theorem clear_eq (x : ι → K) (i : ι) (y : ι → K) :
    clearRow E x i y = y - (y i / x i) • x := by
  funext k
  simp [clearRow, List.Vector.get_ofFn]

theorem invariant (x : ι → K) (i : ι) (rs : List (ι → K)) :
    space (x :: rs) = space (rs.map (clearRow E x i)) ⊔ K ∙ x := by
  rw [cons]
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right)
  · apply span_le.mpr
    intro y hy
    have h := member (List.mem_map_of_mem (f := clearRow E x i) (show y ∈ rs from hy))
    rw [clear_eq] at h
    have g : (y i / x i) • x ∈ K ∙ x := smul_mem _ _ (mem_span_singleton_self _)
    have := add_mem (mem_sup_left h) (mem_sup_right g)
    rw [sub_add_cancel] at this
    exact this
  · apply span_le.mpr
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    rw [clear_eq]
    exact sub_mem (mem_sup_left (member hz))
      (mem_sup_right (smul_mem _ _ (mem_span_singleton_self _)))

theorem outside {x : ι → K} {i : ι} (hi : x i ≠ 0) (rs : List (ι → K)) :
    x ∉ space (rs.map (clearRow E x i)) := by
  have h : space (rs.map (clearRow E x i)) ≤
      LinearMap.ker (LinearMap.proj i : (ι → K) →ₗ[K] K) := by
    apply span_le.mpr
    intro y hy
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.proj_apply, clear_eq]
    simp [div_mul_cancel₀ _ hi]
  exact fun hx => hi (LinearMap.mem_ker.mp (h hx))

variable [DecidableEq K]

def pivot (x : ι → K) :=
  Scan.first (fun i => decide (x i ≠ 0)) ((List.finRange n).map E.symm)

theorem pivot_zero : pivot E (0 : ι → K) = (none, n) := by
  have miss (xs : List ι) :
      Scan.first (fun i => decide ((0 : ι → K) i ≠ 0)) xs = (none, xs.length) := by
    induction xs with
    | nil => rfl
    | cons i xs ih => rw [Scan.first, ih]; simp
  simpa only [pivot, List.length_map, List.length_finRange] using miss ((List.finRange n).map E.symm)

theorem pivot_nonzero {x : ι → K} (hx : x ≠ 0) :
    ∃ i k, pivot E x = (some i, k) ∧ x i ≠ 0 ∧ k ≤ n := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  obtain ⟨i, _, k, he, hn, bound⟩ := Scan.found (fun i => decide (x i ≠ 0))
    ((List.finRange n).map E.symm) ⟨j, List.mem_map.mpr ⟨E j, List.mem_finRange _, E.symm_apply_apply _⟩,
      decide_eq_true hj⟩
  exact ⟨i, k, he, of_decide_eq_true hn, by simpa using bound⟩

/-- Each row below a pivot uses one division and two operations per
coordinate. The fuel is the number of input rows. -/
def eliminate : ℕ → List (ι → K) → ℕ × ℕ
  | 0, _ | _+1, [] => (0, 0)
  | m+1, x :: rs =>
    let p := pivot E x
    match p.1 with
    | none =>
      let r := eliminate m rs
      (r.1, p.2 + r.2)
    | some i =>
      let r := eliminate m (rs.map (clearRow E x i))
      (r.1 + 1, p.2 + rs.length * (1 + 2*n) + r.2)

def run (rs : List (ι → K)) := eliminate E rs.length rs

def cost (m n : ℕ) := m * n + m^2 * (1 + 2*n)

theorem cost_mono {a b : ℕ} (h : a ≤ b) (n : ℕ) : cost a n ≤ cost b n :=
  Nat.add_le_add (Nat.mul_le_mul_right _ h) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _))

theorem cost_step (m n : ℕ) :
    n + m * (1 + 2*n) + cost m n ≤ cost (m+1) n := by
  unfold cost
  nlinarith

variable [Fintype ι]

theorem eliminate_spec (m : ℕ) (rs : List (ι → K)) (len : rs.length = m) :
    (eliminate E m rs).1 = finrank K (space rs) ∧ (eliminate E m rs).2 ≤ cost m n := by
  induction m generalizing rs with
  | zero =>
    have : rs = [] := List.length_eq_zero_iff.mp len
    subst rs
    have empty : space ([] : List (ι → K)) = ⊥ := by
      unfold space
      rw [show {x : ι → K | x ∈ ([] : List (ι → K))} = ∅ by ext; simp, span_empty]
    rw [empty, finrank_bot]
    exact ⟨rfl, Nat.zero_le _⟩
  | succ m ih =>
    cases rs with
    | nil => simp at len
    | cons x rs =>
      have hr := Nat.succ.inj len
      have step := cost_step m n
      by_cases hx : x = 0
      · subst x
        obtain ⟨eq, bound⟩ := ih rs hr
        rw [eliminate, pivot_zero, cons, span_singleton_eq_bot.mpr rfl, sup_bot_eq]
        exact ⟨eq, by change n + (eliminate E m rs).2 ≤ _; omega⟩
      obtain ⟨i, k, pivoted, hi, hk⟩ := pivot_nonzero E hx
      obtain ⟨eq, bound⟩ := ih (rs.map (clearRow E x i)) (by rw [List.length_map, hr])
      rw [eliminate, pivoted, invariant E x i, Rank.gain (outside E hi rs)]
      refine ⟨congrArg Nat.succ eq, ?_⟩
      change k + rs.length * (1 + 2*n) + (eliminate E m (rs.map (clearRow E x i))).2 ≤ _
      rw [hr]
      omega

theorem run_spec (rs : List (ι → K)) :
    (run E rs).1 = finrank K (space rs) ∧ (run E rs).2 ≤ cost rs.length n :=
  eliminate_spec E _ rs rfl

end Andreev.Elimination
