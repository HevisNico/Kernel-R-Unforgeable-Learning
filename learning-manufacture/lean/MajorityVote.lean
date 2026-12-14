module

public import MajorityDepth
public import Mathlib.Tactic.FieldSimp
public import MajorityTransfer

/-! A logarithmic-depth Boolean formula for majority via random ternary
voting. The input is fixed before sampling. The final union bound gives
one deterministic formula valid on the entire cube. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.Depth
open scoped BigOperators
open Words

def vote (a b c : Bool) := (a && b) || ((a || b) && c)
def wrong (b a : Bool) : ℝ := if a = b then 0 else 1

variable {X I : Type} {v : I → X → Bool} {d : ℕ}

theorem disj {f g : X → Bool} (a : Formula v d f) (b : Formula v d g) :
    Formula v (d+1) (fun x => f x || g x) := by
  have h := Formula.neg (Formula.both (.neg a) (.neg b))
  simpa using h

theorem voting {f g k : X → Bool} (a : Formula v d f) (b : Formula v d g)
    (c : Formula v d k) : Formula v (d+3) (fun x => vote (f x) (g x) (k x)) :=
  disj (.pad (.both a b)) (.both (disj a b) (.pad c))

private theorem error_identity (y a b c : Bool) :
    wrong y (vote a b c) = wrong y a * wrong y b +
      (wrong y a + wrong y b - 2*wrong y a*wrong y b)*wrong y c := by
  cases y <;> cases a <;> cases b <;> cases c <;> norm_num [vote,wrong]

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

theorem vote_error (y : Bool) (f : Ω → Bool) :
    (𝔼 w : Ω × Ω × Ω, wrong y (vote (f w.1) (f w.2.1) (f w.2.2))) =
      nextError (𝔼 i, wrong y (f i)) := by
  let z := fun i => wrong y (f i)
  let p := 𝔼 i, z i
  have inner (a b : Ω) :
      (𝔼 c, wrong y (vote (f a) (f b) (f c))) =
        z a*z b + (z a + z b - 2*z a*z b)*p := by
    simp_rw [error_identity]
    rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect]
  have middle (a : Ω) : (𝔼 w : Ω × Ω, wrong y (vote (f a) (f w.1) (f w.2))) =
      z a*p + (z a + p - 2*z a*p)*p := by
    rw [← Finset.univ_product_univ,Finset.expect_product]
    simp_rw [inner]
    rw [Finset.expect_add_distrib,← Finset.mul_expect,← Finset.expect_mul,
      Finset.expect_sub_distrib, Finset.expect_add_distrib, Fintype.expect_const,← Finset.mul_expect]
  rw [← Finset.univ_product_univ,Finset.expect_product]
  simp_rw [middle]
  rw [Finset.expect_add_distrib,← Finset.expect_mul,← Finset.expect_mul,
    Finset.expect_sub_distrib, Finset.expect_add_distrib,Fintype.expect_const,
    ← Finset.expect_mul, ← Finset.mul_expect]
  change p*p + (p+p-2*p*p)*p = nextError p
  unfold nextError
  ring

def initial {l : ℕ} (x : Block l) :=
  𝔼 i, wrong (majority x) (x i)

theorem initial_gap {l L : ℕ} (hl : 2*l+1 ≤ 2^L) (x : Block l) :
    0 ≤ initial x ∧ 1 ≤ (2:ℝ)^L * (1-2*initial x) := by
  have count : (2*(Finset.univ.filter fun i => x i ≠ majority x).card) ≤ 2*l := by
    have e := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => x i = true)
    rw [Finset.card_univ, Fintype.card_fin] at e
    unfold majority
    by_cases h : l < (Finset.univ.filter fun i => x i = true).card <;> simp [h] at e ⊢ <;> omega
  have eq : initial x = ((Finset.univ.filter fun i => x i ≠ majority x).card:ℝ)/(2*l+1) := by
    rw [initial, Finset.expect_eq_sum_div_card]
    have w (i) : wrong (majority x) (x i) = if x i ≠ majority x then 1 else 0 := by
      unfold wrong; split <;> simp_all
    simp_rw [w]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
      Fintype.card_fin]
    push_cast
    rfl
  rw [eq]
  refine ⟨by positivity,?_⟩
  have h : (2:ℝ)*l+1 ≤ 2^L := by exact_mod_cast hl
  have c : (2:ℝ)*(Finset.univ.filter fun i => x i ≠ majority x).card ≤ 2*l := by
    exact_mod_cast count
  have a : (1:ℝ)/(2*l+1) ≤ 1 - 2*((Finset.univ.filter fun i => x i ≠ majority x).card:ℝ)/(2*l+1) := by
    field_simp
    linarith
  rw [← mul_div_assoc]
  refine le_trans ?_ (mul_le_mul h a (by positivity) (by positivity))
  field_simp
  exact le_rfl


abbrev query (l : ℕ) (i : Fin (2*l+1)) (x : Block l) := x i

private theorem ensemble (l t : ℕ) :
    ∃ (S : Type) (_ : Fintype S) (_ : Nonempty S) (f : S → Block l → Bool),
      (∀ s, Formula (query l) (3*t) (f s)) ∧
      ∀ x, (𝔼 s, wrong (majority x) (f s x)) = err (initial x) t := by
  induction t with
  | zero =>
    exact ⟨Fin (2*l+1),inferInstance,inferInstance,query l,fun i => .input i,fun x => rfl⟩
  | succ t ih =>
    obtain ⟨S,fs,ns,f,hf,he⟩ := ih
    refine ⟨S × S × S,inferInstance,inferInstance,
      fun w x => vote (f w.1 x) (f w.2.1 x) (f w.2.2 x),?_,?_⟩
    · intro w
      rw [Nat.mul_succ]
      exact voting (hf _) (hf _) (hf _)
    · intro x
      rw [vote_error (majority x) (fun s => f s x),he,err]

theorem formula (l L : ℕ) (hl : 2*l+1 ≤ 2^L) :
    Formula (query l) (3*(4*L+1+L)) (majority (l := l)) := by
  obtain ⟨S,fs,ns,f,hf,he⟩ := ensemble l (4*L+1+L)
  let loss := fun s => ∑ x, wrong (majority x) (f s x)
  have small : (𝔼 s, loss s) < 1 := by
    unfold loss
    rw [Finset.expect_sum_comm]
    have bound (x : Block l) (_ : x ∈ Finset.univ) :
        (𝔼 s, wrong (majority x) (f s x)) ≤ (1/2:ℝ)^(2*l+1)/3 := by
      rw [he,le_div_iff₀ (by norm_num),mul_comm]
      obtain ⟨a,b⟩ := initial_gap hl x
      exact (amplify L a b L).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hl)
    refine lt_of_le_of_lt (Finset.sum_le_sum bound) ?_
    rw [Finset.sum_const,Finset.card_univ, nsmul_eq_mul]
    simp only [Block, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat,div_pow,one_pow]
    field_simp
    norm_num
  by_contra no
  apply (not_le_of_gt small)
  refine Finset.le_expect Finset.univ_nonempty ?_
  intro s _
  have ne : f s ≠ majority := fun e => no (e ▸ hf s)
  obtain ⟨x,hx⟩ := Function.ne_iff.mp ne
  have nn (y) (_ : y ∈ Finset.univ) : (0:ℝ) ≤ wrong (majority y) (f s y) := by
    unfold wrong; split <;> norm_num
  exact le_trans (by simp [wrong,hx]) (Finset.single_le_sum nn (Finset.mem_univ x))

end GrowingDegree.Depth
