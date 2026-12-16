module

public import ExposureStop

/-! Uniform resampling on a face chosen by a transcript, and a union only
over directions. The bad event is evaluated at the original uniform input. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

variable {X Y I O : Type} [Fintype X] [DecidableEq I] [Fintype I] {d e K : ℕ}

def ind (P : Prop) : ℝ := if P then 1 else 0
def prob (P : X → Prop) : ℝ := 𝔼 x, ind (P x)

theorem indicator_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split <;> simp

theorem union_bound {J : Type} (s : Finset J) (p : J → X → Prop) {q : X → Prop}
    (h : ∀ x, q x → ∃ j ∈ s, p j x) {δ : ℝ} (hb : ∀ j ∈ s, prob (p j) ≤ δ) :
    prob q ≤ s.card * δ := by
  have he (x) : ind (q x) ≤ ∑ j ∈ s, ind (p j x) := by
    by_cases hq : q x
    · obtain ⟨j,hj,hp⟩ := h x hq
      have := single_le_sum (f := fun i => ind (p i x))
        (fun i _ => indicator_nonneg _) hj
      simpa [ind,hq,hp] using this
    exact (show ind (q x) = 0 by simp [ind,hq]).le.trans
      (sum_nonneg fun _ _ => indicator_nonneg _)
  have he' : (𝔼 x, ∑ j ∈ s, ind (p j x)) = ∑ j ∈ s, prob (p j) := by
    simp only [prob,expect_eq_sum_div_card,div_eq_mul_inv,← sum_mul]
    rw [sum_comm]
  exact (expect_le_expect (fun x _ => he x)).trans (he'.le.trans
    ((sum_le_sum hb).trans (by rw [sum_const,nsmul_eq_mul])))

theorem resample_shift (S : Bits I → Finset I)
    (hs : ∀ x y, agrees (S x) x y → S y = S x) (g : Bits I → ℝ) :
    (𝔼 x, g x) = 𝔼 x, 𝔼 z : Bits ↥(S x), g (shift (S x) x z) := by
  let f := fun (y x : Bits I) => shift (S x) x (proj (S x) y)
  have inv (y : Bits I) : Function.Involutive (f y) := by
    intro x
    have eq : S (f y x) = S x :=
      hs x _ (fun i hi => by simp [f,shift,hi])
    change shift (S (f y x)) (f y x) (proj (S (f y x)) y) = x
    rw [eq]
    funext i
    by_cases hi : i ∈ S x
    · simp [f,shift,proj,hi]
    simp [f,shift,hi]
  have e (y : Bits I) : (𝔼 x, g (f y x)) = 𝔼 x, g x :=
    Fintype.expect_equiv (inv y).toPerm _ _ fun _ => rfl
  calc
    _ = 𝔼 y, 𝔼 x, g (f y x) := by simp_rw [e,Fintype.expect_const]
    _ = _ := by
      rw [expect_comm]
      apply expect_congr rfl
      intro x _
      rw [fill_avg (S x)]
      have hz (y : Bits I) (z : Bits ↥(S x)) : proj (S x) (ProbeBounds.fill (S x) y z) = z := by
        funext i; simp [proj,ProbeBounds.fill]
      simp only [f,hz,Fintype.expect_const]

theorem selected (S : Bits I → Finset I) (hS : ∀ x, (S x).card = K)
    (bad : Finset I → Bits I → Prop) {δ : ℝ}
    (hbad : ∀ s : Finset I, s.card = K → prob (bad s) ≤ δ) :
    prob (fun x => bad (S x) x) ≤ (Fintype.card I).choose K * δ := by
  have hs : ∀ s ∈ powersetCard K (univ : Finset I), prob (bad s) ≤ δ :=
    fun s h => hbad s (mem_powersetCard.mp h).2
  have he := union_bound _ bad (q := fun x => bad (S x) x)
    (fun x hx => ⟨S x,mem_powersetCard.mpr ⟨subset_univ _,hS x⟩,hx⟩) hs
  rwa [card_powersetCard,card_univ] at he

theorem abs_avg [Nonempty X] {g : X → ℝ} {a : ℝ} (p : X → Prop) (ha : 0 ≤ a)
    (hb : ∀ x, |g x| ≤ 1) (hg : ∀ x, ¬p x → |g x| ≤ a) :
    |𝔼 x, g x| ≤ a + prob p := by
  have he (x) : |g x| ≤ a + ind (p x) := by
    by_cases hp : p x
    · simpa [ind,hp] using (hb x).trans (le_add_of_nonneg_left ha)
    simpa [ind,hp] using hg x hp
  have eq : (𝔼 x, (a + ind (p x))) = a + prob p := by
    rw [expect_add_distrib,Fintype.expect_const]; rfl
  have nh : -(𝔼 x, (a + ind (p x))) = 𝔼 x, -(a + ind (p x)) := by
    rw [expect_eq_sum_div_card,expect_eq_sum_div_card,sum_neg_distrib,neg_div]
  rw [← eq,abs_le,nh]
  exact ⟨expect_le_expect (fun x _ => (abs_le.mp (he x)).1),
    expect_le_expect (fun x _ => (abs_le.mp (he x)).2)⟩

def table (f : Bits I → Y) (s : Finset I) (x : Bits I) (z : Bits ↥s) :=
  f (shift s x z)

variable [Fintype O]

def exceptional {J : Type} [Fintype J] [DecidableEq J] (e : ℕ) (u : O → Y → ℝ) (a : ℝ)
    (T : Bits J → Y) : Prop :=
  ∃ b ∈ family O (univ : Finset J) e, a < |𝔼 z, u (b z) (T z)|

theorem transfer (f : Bits I → Y) (h : Fintype.card I = K+d) (hk : e ≤ K)
    (u : O → Y → ℝ) (hu : ∀ o y, |u o y| ≤ 1) {a δ : ℝ} (ha : 0 ≤ a)
    (hb : ∀ s : Finset I, s.card = K →
      prob (fun x => exceptional e u a (table f s x)) ≤ δ)
    {b : Bits I → O} (ht : Policy I O (d+e) b) :
    |𝔼 x, u (b x) (f x)| ≤ a + (Fintype.card I).choose K * δ := by
  obtain ⟨S,hS,_⟩ := cut (K := K) (d := d) (e := e) (ht.mem (by omega)) (by rwa [card_univ])
  let bad := fun s x => exceptional e u a (table f s x)
  rw [resample_shift S hS.stable]
  refine le_trans (abs_avg (fun x => bad (S x) x) ha ?_ ?_)
    (add_le_add_right (selected S hS.size bad hb) _)
  · intro x
    refine abs_le.mpr ⟨?_,?_⟩
    · exact (Fintype.expect_const (ι := Bits ↥(S x)) _).symm.le.trans
        (expect_le_expect fun _ _ => (abs_le.mp (hu _ _)).1)
    exact (expect_le_expect fun _ _ => (abs_le.mp (hu _ _)).2).trans (Fintype.expect_const _).le
  intro x hx
  exact le_of_not_gt fun hg => hx ⟨_,hS.local_mem hk x,hg⟩

end Exposure
