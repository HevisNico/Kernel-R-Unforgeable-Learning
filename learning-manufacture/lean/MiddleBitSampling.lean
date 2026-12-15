module

public import MiddleBitTarget

/-! Uniform sampling of binary words, restriction to a valuation class,
and elementary probability estimates. -/
@[expose] public section
noncomputable section
namespace MiddleBit
open Finset
open scoped BigOperators Classical

variable {α β : Type} {s : Finset α} {n : ℕ}

def prob (s : Finset α) (P : α → Prop) : ℚ := 𝔼 x ∈ s, flag (P x)

theorem prob_mono {P Q : α → Prop} (h : ∀ x ∈ s, P x → Q x) : prob s P ≤ prob s Q := by
  refine expect_le_expect fun x hx => ?_
  by_cases hp : P x
  · simp [flag,hp,h x hx hp]
  exact (show flag (P x) = 0 by simp [flag,hp]).le.trans (flag_nn _)

theorem union_two (s : Finset α) (P Q : α → Prop) :
    prob s (fun x => P x ∨ Q x) ≤ prob s P + prob s Q := by
  unfold prob
  rw [← expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  by_cases hp : P x <;> by_cases hq : Q x <;> norm_num [flag,hp,hq]

theorem union_le {P : α → Prop} (t : Finset β) (Q : β → α → Prop) {b : ℚ}
    (h : ∀ x ∈ s, P x → ∃ i ∈ t, Q i x)
    (hu : ∀ i ∈ t, prob s (Q i) ≤ b) : prob s P ≤ t.card * b := by
  calc
    _ ≤ 𝔼 x ∈ s, ∑ i ∈ t, flag (Q i x) := by
      refine expect_le_expect fun x hx => ?_
      by_cases hp : P x
      · obtain ⟨i,hi,he⟩ := h x hx hp
        exact (show flag (P x) ≤ flag (Q i x) by simp [flag,hp,he]).trans
          (single_le_sum (f := fun j => flag (Q j x)) (fun _ _ => flag_nn _) hi)
      exact (show flag (P x) = 0 by simp [flag,hp]).le.trans
        (sum_nonneg fun _ _ => flag_nn _)
    _ ≤ _ := by
      rw [expect_sum_comm]
      exact (sum_le_sum hu).trans (by simp)

theorem discard (s : Finset α) (P Q : α → Prop) :
    prob s P - prob s (fun x => P x ∧ ¬ Q x) ≤ prob s (fun x => P x ∧ Q x) := by
  rw [sub_le_iff_le_add]
  exact (prob_mono fun x _ hx => (show (P x ∧ Q x) ∨ (P x ∧ ¬ Q x) from
    (em (Q x)).imp (And.intro hx) (And.intro hx))).trans (union_two s _ _)

theorem markov (s : Finset α) (f : α → ℚ) (hf : ∀ x, 0 ≤ f x)
    {a b : ℚ} (ha : 0 < a) (hb : (𝔼 x ∈ s, f x) ≤ a*b) :
    prob s (fun x => a < f x) ≤ b := by
  apply le_of_mul_le_mul_left _ ha
  unfold prob
  rw [mul_expect]
  refine le_trans (expect_le_expect ?_) hb
  intro i _
  by_cases h : a < f i
  · simpa [flag,h] using h.le
  simpa [flag,h] using hf i

abbrev words (n : ℕ) := (range n).powerset
abbrev Pair := Word × Word
abbrev space (n : ℕ) := words n ×ˢ words n

def val (n : ℕ) (x : Word) : G n := num x

theorem val_inj {x y : Word} (hx : x ⊆ range n) (hy : y ⊆ range n)
    (he : val n x = val n y) : x = y := by
  have hh := congrArg ZMod.val he
  unfold val at hh
  rw [ZMod.val_natCast_of_lt (num_lt hx),ZMod.val_natCast_of_lt (num_lt hy)] at hh
  exact num_inj hh

theorem outside {L : Word} (h : L ⊆ range n) (f : Word → ℚ) :
    (𝔼 x ∈ words n, f (x \ L)) = 𝔼 x ∈ (range n \ L).powerset, f x := by
  let B := range n \ L
  have eq : (𝔼 x ∈ words n, f (x \ L)) = 𝔼 z ∈ B.powerset ×ˢ L.powerset, f z.1 := by
    refine expect_bij' (fun x _ => (x \ L,x ∩ L)) (fun z _ => z.1 ∪ z.2)
      ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hx
      exact mem_product.mpr ⟨mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp hx)
        (Subset.refl _)),mem_powerset.mpr inter_subset_right⟩
    · rintro ⟨a,b⟩ hz
      obtain ⟨ha,hb⟩ := mem_product.mp hz
      exact mem_powerset.mpr (union_subset ((mem_powerset.mp ha).trans sdiff_subset)
        ((mem_powerset.mp hb).trans h))
    · intro x _
      ext i
      simp only [mem_union,mem_inter,mem_sdiff]
      grind
    rintro ⟨a,b⟩ hz
    obtain ⟨ha,hb⟩ := mem_product.mp hz
    have hh : ∀ i ∈ a, i ∉ L := fun _ hi => (mem_sdiff.mp (mem_powerset.mp ha hi)).2
    have he : b ⊆ L := mem_powerset.mp hb
    apply Prod.ext <;> ext i <;> simp only [mem_sdiff,mem_inter,mem_union] <;> grind
  rw [eq,expect_product]
  simp_rw [expect_const L.powerset_nonempty]
  rfl

def Layer (e : ℕ) (Y : G n) : Prop := ∃ b, mult e b = Y

/-- Only use surjectivity onto the layer. The loss is harmless for the
union bound, and no independence is assumed after filtering. -/
theorem on_layer (e : ℕ) (P : G n → Prop) :
    prob (words n) (fun y => Layer e (val n y) ∧ P (val n y)) ≤
      prob univ (fun b : G n => P (mult e b)) := by
  let s := (words n).filter fun y => Layer e (val n y) ∧ P (val n y)
  let t := univ.filter fun b : G n => P (mult e b)
  have hc : s.card ≤ t.card := by
    refine le_trans (card_le_card_of_injOn (val n) (t := t.image (mult e)) ?_ ?_) card_image_le
    · intro y hy
      obtain ⟨_,⟨b,hb⟩,hp⟩ := mem_filter.mp hy
      exact mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,hb.symm ▸ hp⟩,hb⟩
    intro x hx y hy he
    exact val_inj (mem_powerset.mp (mem_filter.mp hx).1)
      (mem_powerset.mp (mem_filter.mp hy).1) he
  unfold prob
  rw [flag_avg,flag_avg,card_univ,ZMod.card,card_powerset,card_range]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem layer_pair (e : ℕ) (P : Word → G n → Prop) :
    prob (space n) (fun z => Layer e (val n z.2) ∧ P z.1 (val n z.2)) ≤
      𝔼 b : G n, 𝔼 x ∈ words n, flag (P x (mult e b)) := by
  unfold prob
  rw [expect_product,expect_comm univ]
  exact expect_le_expect fun x _ => on_layer e (P x)

def toggle (i : ℕ) (x : Word) := if i ∈ x then x.erase i else insert i x

theorem mem_toggle (i j : ℕ) (x : Word) :
    j ∈ toggle i x ↔ if j = i then j ∉ x else j ∈ x := by
  by_cases h : j = i <;> by_cases hi : i ∈ x <;> simp [toggle,hi,h]

theorem toggle_sub {i : ℕ} {x : Word} (hi : i < n) (hx : x ⊆ range n) :
    toggle i x ⊆ range n := by
  unfold toggle
  split
  · exact (erase_subset _ _).trans hx
  exact insert_subset (mem_range.mpr hi) hx

theorem toggle_avg {i : ℕ} (hi : i < n) (f : Word → ℚ) :
    (𝔼 x ∈ words n, f (toggle i x)) = 𝔼 x ∈ words n, f x := by
  have hin (x : Word) (hx : x ∈ words n) := mem_powerset.mpr (toggle_sub hi (mem_powerset.mp hx))
  have inv (x : Word) : toggle i (toggle i x) = x := by
    ext j
    simp only [mem_toggle]
    split <;> simp
  exact expect_bij' (fun x _ => toggle i x) (fun x _ => toggle i x)
    hin hin (fun x _ => inv x) (fun x _ => inv x) (fun _ _ => rfl)

theorem swap_prob (P : Pair → Prop) :
    prob (space n) (fun z => P z.swap) = prob (space n) P := by
  unfold prob
  rw [expect_product,expect_product,expect_comm]
  rfl

end MiddleBit
