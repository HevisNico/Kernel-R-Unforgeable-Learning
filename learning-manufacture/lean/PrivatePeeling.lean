module

public import FibreComparison
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

/-! Exact joint uniformity on exceptional rows (§5) and the hybrid endpoint. -/
@[expose] public section
noncomputable section
namespace GrowingDegree
open scoped BigOperators
open Function

variable {I J A : Type*} [DecidableEq I] [DecidableEq J]

/-- A usable private variable on a specified set of rows. -/
def Pivot (F : (I → A) → J → A) (B : Finset J) (i : I) (j : J) : Prop :=
  (∀ x, Bijective fun a => F (update x i a) j) ∧
  ∀ x a k, k ∈ B → k ≠ j → F (update x i a) k = F x k

def Reads (B : Finset J) (T : (J → A) → Bool) : Prop :=
  ∀ x y, (∀ j ∈ B, x j = y j) → T x = T y

def Peelable (F : (I → A) → J → A) (B : Finset J) : Prop :=
  ∀ C ⊆ B, C.Nonempty → ∃ j ∈ C, ∃ i, Pivot F C i j

omit [DecidableEq J] in
theorem after_pin (F : (I → A) → J → A) (B : Finset J)
    (two : ∀ C ⊆ B, C.Nonempty → ∃ i k, i ≠ k ∧
      (∃ j ∈ C, Pivot F C i j) ∧ (∃ j ∈ C, Pivot F C k j))
    (p : I) (b : A) : Peelable (fun x => F (update x p b)) B := by
  intro C sub ne
  obtain ⟨i,k,d,hi,hk⟩ := two C sub ne
  have avail : ∃ q, q ≠ p ∧ ∃ j ∈ C, Pivot F C q j := by
    by_cases h : i = p
    · exact ⟨k,h ▸ d.symm,hk⟩
    · exact ⟨i,h,hi⟩
  obtain ⟨q,h,j,m,l,r⟩ := avail
  refine ⟨j,m,q,?_,?_⟩
  · intro x
    simp only [update_comm h]
    exact l _
  · intro x a t ht nt
    simp only [update_comm h]
    exact r _ _ _ ht nt

variable [Fintype I] [Fintype J] [Fintype A] [Nonempty A]

def law (F : (I → A) → J → A) (T : (J → A) → Bool) : ℝ :=
  𝔼 x, bit (T (F x))

def uniform (T : (J → A) → Bool) : ℝ := 𝔼 x, bit (T x)

private def exchange (i : I) : (I → A) × A ≃ (I → A) × A :=
  Involutive.toPerm (fun w => (update w.1 i w.2,w.1 i)) (by
    rintro ⟨x,a⟩
    simp)

private theorem fresh (i : I) (T : (I → A) → ℝ) :
    (𝔼 x, T x) = 𝔼 x, 𝔼 a, T (update x i a) := by
  have h := Fintype.expect_equiv (exchange (A := A) i)
    (fun w => T (update w.1 i w.2)) (fun w => T w.1) (fun _ => rfl)
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_product] at h
  simpa only [Fintype.expect_const] using h.symm

omit [Fintype J] in
theorem integrate (F : (I → A) → J → A) (T : (J → A) → Bool)
    {B : Finset J} {i : I} {j : J} (p : Pivot F B i j) (h : Reads B T) :
    law F T = 𝔼 a, law F (T ∘ fun y => update y j a) := by
  unfold law
  simp only [Function.comp_apply]
  rw [fresh i, Finset.expect_comm (f := fun a x => bit (T (update (F x) j a)))]
  refine Finset.expect_congr rfl ?_
  intro x _
  refine Fintype.expect_equiv (Equiv.ofBijective _ (p.1 x)) _ _ ?_
  intro a
  apply congrArg bit
  refine h _ _ ?_
  intro k hk
  by_cases e : k = j
  · subst k
    simp
  · simp [e,p.2 x a k hk e]

theorem peel (F : (I → A) → J → A) (B : Finset J) (p : Peelable F B)
    (T : (J → A) → Bool) (h : Reads B T) : law F T = uniform T := by
  induction B using Finset.strongInductionOn generalizing T with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with rfl | ne
    · have eq : ∀ y, T y = T (F (Classical.arbitrary _)) :=
        fun y => h y _ (by simp)
      simp only [law,uniform,eq,Fintype.expect_const]
    obtain ⟨j,hj,i,hp⟩ := p B (Finset.Subset.refl _) ne
    rw [integrate F T hp h]
    unfold uniform
    rw [fresh j (fun y => bit (T y)), Finset.expect_comm (f :=
      fun x a => bit (T (update x j a)))]
    refine Finset.expect_congr rfl ?_
    intro a _
    refine ih (B.erase j) (Finset.erase_ssubset hj)
      (fun C sub => p C (sub.trans (Finset.erase_subset _ _))) _ ?_
    intro x y he
    apply h
    intro k hk
    by_cases e : k = j
    · simp [e]
    · simp [e, he k (Finset.mem_erase.mpr ⟨e,hk⟩)]


def put (j : J) (a : A) (y : J → A) := update y j a

theorem endpoint (F : (I → A) → J → A) (B : Finset J) (p : Peelable F B)
    (rows : List J) (T : (J → A) → Bool)
    (h : ∀ x y, (∀ j, j ∈ B ∨ j ∈ rows → x j = y j) → T x = T y) :
    replaceRows (law F) put rows T = uniform T := by
  induction rows generalizing T with
  | nil => exact peel F B p T (fun x y e => h x y (by simpa using e))
  | cons j js ih =>
    rw [replaceRows]
    have unif : uniform T = 𝔼 a, uniform (T ∘ put j a) := by
      unfold uniform
      rw [fresh j (fun y => bit (T y)), Finset.expect_comm]
      rfl
    rw [unif]
    refine Finset.expect_congr rfl ?_
    intro a _
    apply ih
    intro x y he
    apply h
    intro k hk
    by_cases eq : k = j
    · simp [eq,put]
    · have h' : k ∈ B ∨ k ∈ js := by simpa [eq] using hk
      simp [put,eq,he k h']

/-- Finite deterministic conclusion of the hybrid. The conditional laws
and their pairwise bounds are needed only on the replacement list. -/
theorem generator_bound {K : Type*} (F : (I → A) → J → A)
    (B : Finset J) (p : Peelable F B) (rows : List J)
    (cover : ∀ j, j ∈ B ∨ j ∈ rows)
    (c : K → (J → A) → Bool) (d : ℕ) (δ : J → ℝ)
    (closed : ∀ j ∈ rows, ∀ a i, Poly c 1 (fun y => c i (put j a y)))
    (ν : J → A → ((J → A) → Bool) → ℝ)
    (split : ∀ j ∈ rows, ∀ U, law F U = 𝔼 b, ν j b (fun y => U (put j b y)))
    (gap : ∀ j ∈ rows, ∀ T, Poly c d T → ∀ a b,
      |ν j a (T ∘ put j a) - ν j b (T ∘ put j a)| ≤ δ j)
    (T : (J → A) → Bool) (test : Poly c d T) :
    |law F T - uniform T| ≤ (rows.map δ).sum := by
  rw [← endpoint F B p rows T (fun x y h => congrArg T (funext fun j => h j (cover j)))]
  refine hybrid _ _ c _ d _ closed ?_ T test
  intro j hj U hu
  exact one_row _ (ν j) _ U (split j hj)
    (fun a b y => by simp [put]) (gap j hj U hu)



/-- Shared finite reduction for A and B. The sampler uses fresh coins s,
with a failure indicator depending on the row and coins alone. No
independence between different rows' failures is required. -/
theorem sampler_bound {K X S D : Type*} [Fintype X] [Nonempty X]
    [Fintype S] [Nonempty S] (F : (I → A) → J → A)
    (B : Finset J) (p : Peelable F B) (rows : List J)
    (cover : ∀ j, j ∈ B ∨ j ∈ rows)
    (c : K → (J → A) → Bool) (d : ℕ)
    (closed : ∀ j ∈ rows, ∀ a i, Poly c 1 (fun y => c i (put j a y)))
    (ν : J → A → ((J → A) → Bool) → ℝ)
    (split : ∀ j ∈ rows, ∀ U, law F U = 𝔼 b, ν j b (fun y => U (put j b y)))
    (v : D → X → Bool) (f : X → Bool) (hf : Balanced f)
    {ε : ℝ} (hε : 0 ≤ ε)
    (corr : ∀ P, Poly v d P → |𝔼 x, phase (f x) (P x)| ≤ ε)
    (V : J → A → A → S → X → J → A) (bad : J → S → Bool)
    (sample : ∀ j ∈ rows, ∀ a b U x,
      (𝔼 s, bit (U (V j a b s x))) = ν j (if f x then a else b) U)
    (literal : ∀ j ∈ rows, ∀ a b s, bad j s = false →
      ∀ i, Poly v 1 (fun x => c i (V j a b s x)))
    (T : (J → A) → Bool) (test : Poly c d T) :
    |law F T - uniform T| ≤ (rows.map fun j => ε + 𝔼 s, bit (bad j s)).sum := by
  refine generator_bound F B p rows cover c d _ closed ν split ?_ T test
  intro j hj U hu a b
  let R := U ∘ put j a
  have hr : Poly c d R := hu.substitute _ (closed j hj a)
  exact projected_gap f hf (V j a b) R (fun t => ν j (if t then a else b) R)
    (sample j hj a b R) (bad j) hε c v hr (literal j hj a b) corr

end GrowingDegree
