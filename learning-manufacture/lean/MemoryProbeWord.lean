import MemoryProbeMain

/-!
# The test in the coordinates of the simultaneous frame

Integrate out the dummy positions of the tree calculation. The resulting
test is just a sum on the observed word space, unchanged by any bijection
transporting both the word law and its independent reference law.
-/

namespace MemoryProbe

noncomputable section

open Finset
open Real (log logb)

variable {I V X Y : Type} [Fintype I] [DecidableEq I]

/-- Restricting independent draws to a subset gives the product on that subset. -/
private theorem restrict_product [Fintype Y] (s : Finset I) (μ : Y → ℝ)
    (hμ : ∑ y, μ y = 1) (F : (↥s → Y) → ℝ) :
    (∑ w : I → Y, (∏ i, μ (w i)) * F (fun i => w i.val)) =
      ∑ v : ↥s → Y, (∏ i, μ (v i)) * F v := by
  classical
  let trim := fun (w : I → Y) (i : ↥s) => w i.val
  have mass (v : ↥s → Y) :
      (∑ w : I → Y, if trim w = v then ∏ i, μ (w i) else 0) = ∏ i, μ (v i) := by
    let f := fun (i : I) (y : Y) => if h : i ∈ s then
      (if y = v ⟨i,h⟩ then μ y else 0) else μ y
    have e (w : I → Y) :
        (if trim w = v then ∏ i, μ (w i) else 0) = ∏ i, f i (w i) := by
      split
      · next h =>
          apply prod_congr rfl
          intro i _
          by_cases hi : i ∈ s
          · have hh : w i = v ⟨i,hi⟩ := congrFun h ⟨i,hi⟩
            simp only [f, dite_eq_left hi, ite_eq_left hh]
          simp [f, hi]
      next h =>
        obtain ⟨i, hi⟩ := Function.ne_iff.mp h
        symm
        exact prod_eq_zero (mem_univ i.val) (by simp [f, i.property, show w i.val ≠ v i from hi])
    simp_rw [e]
    rw [← Fintype.prod_sum f]
    have split (i : I) : (∑ y, f i y) = if h : i ∈ s then μ (v ⟨i,h⟩) else 1 := by
      by_cases hi : i ∈ s <;> simp [f, hi, hμ]
    simp_rw [split]
    rw [Fintype.prod_dite]
    simp
    exact prod_congr (by ext; simp) (fun _ _ => rfl)
  simp_rw [← mass]
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm (s := (univ : Finset (↥s → Y)))]
  simp only [Fintype.sum_ite_eq, trim]

variable [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]

/-- Honest simultaneous law on exactly the given edges. -/
def wordLaw (E : Finset (V × V)) (π : X → ℝ) (W : X → X → Y → ℝ) (w : ↥E → Y) : ℝ :=
  ∑ x : V → X, (∏ i, π (x i)) * ∏ e : ↥E, W (x e.val.1) (x e.val.2) (w e)

def klBits {A : Type} [Fintype A] (p q : A → ℝ) : ℝ :=
  (∑ a, p a * log (p a / q a)) / log 2

variable {E : Finset (V × V)} {π : X → ℝ} {μ : Y → ℝ} {L : X → X → Y → ℝ}

theorem tcBits_eq_kl (B : Balanced π μ L) (E : Finset (V × V)) :
    tcBits E π μ L = klBits (wordLaw E π (fun a b y => μ y * L a b y))
      (fun w => ∏ e, μ (w e)) := by
  let d (w : ↥E → Y) := ∑ x : V → X, (∏ i, π (x i)) * ∏ e : ↥E, L (x e.val.1) (x e.val.2) (w e)
  have cut (w : V × V → Y) : frameDensity E π L w = d (fun i => w i.val) := by
    refine sum_congr rfl fun x _ => congrArg ((∏ i, π (x i)) * ·) ?_
    exact (prod_finset_coe (fun e => L (x e.1) (x e.2) (w e)) E).symm
  have product (w : ↥E → Y) : wordLaw E π (fun a b y => μ y * L a b y) w =
      (∏ e, μ (w e)) * d w := by
    unfold wordLaw d
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by rw [prod_mul_distrib, mul_left_comm]
  simp only [tcBits, cut, klBits, product, mul_assoc]
  rw [restrict_product E μ B.norm (fun w => d w * log (d w))]
  congr 1
  apply sum_congr rfl
  intro w _
  rw [mul_div_cancel_left₀ _ (prod_pos (s := univ) (fun e _ => B.letter (w e))).ne']

/-- The measured KL test after a simultaneous recoding of the two laws.
A slot permutation and local alphabet permutations give such a bijection. -/
theorem observed_certificate [Nonempty V] [Nonempty X] {A : Type} [Fintype A]
    (B : Balanced π μ L)
    (asym : ∀ i j, (i,j) ∈ E → (j,i) ∉ E)
    (conn : Connected fun i j => (i,j) ∈ E)
    (hχ : ¬ ∃ c : V → Fin 3, ∀ i j, (i,j) ∈ E → c i ≠ c j)
    (code : A ≃ (↥E → Y)) :
    klBits ((wordLaw E π (fun a b y => μ y * L a b y)) ∘ code)
      (fun a => ∏ e, μ (code a e)) = rank E * logb 2 (scale π μ L) ↔
      DifferenceModel π (fun x z y => μ y * L x z y) := by
  rw [← theorem1_likelihood B asym conn hχ, tcBits_eq_kl B]
  suffices ∀ (P Q : (↥E → Y) → ℝ), klBits (P ∘ code) (Q ∘ code) = klBits P Q by
    exact iff_of_eq (congrArg (fun z => z = rank E * logb 2 (scale π μ L))
      (this (wordLaw E π (fun a b y => μ y * L a b y)) (fun w => ∏ e, μ (w e))))
  intro P Q
  unfold klBits
  exact congrArg (· / log 2) (Fintype.sum_equiv code _ _ fun _ => rfl)

end

end MemoryProbe
