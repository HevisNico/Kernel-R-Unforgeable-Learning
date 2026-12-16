module

public import MiddleBitConsequences

/-! Residuals of an arbitrary function of the input bits. One node per
residual at each level gives a complete diagram in any order. For the
middle bit the residuals at a cut are counted exactly by the rows. -/
@[expose] public section
noncomputable section
namespace SixFifths
open Finset MiddleBit
open scoped Classical

variable {n : ℕ}

/-- The function of the suffix left by assigning the prefix of `x` before cut `h`. -/
def residual (π : Order n) (f : Bits n → Prop) (h : ℕ) (x : Bits n) : Bits n → Prop :=
  fun y => f (merge π h x y)

/-- All residuals at cut `h`. -/
def residuals (π : Order n) (f : Bits n → Prop) (h : ℕ) : Finset (Bits n → Prop) :=
  univ.image (residual π f h)

/-- Fix one more bit of the suffix. -/
def fixBit (g : Bits n → Prop) (i : Input n) (b : Bool) : Bits n → Prop :=
  fun y => g (Function.update y i b)

theorem merge_zero (π : Order n) (x y : Bits n) : merge π 0 x y = y := by
  funext j
  simp [merge]

theorem merge_full (π : Order n) {h : ℕ} (hh : 2*n ≤ h) (x y : Bits n) : merge π h x y = x := by
  funext j
  have := (π j).isLt
  simp only [merge]
  exact ite_eq_left (by omega)

/-- Only the prefix of `x` matters. -/
theorem merge_update (π : Order n) {h : ℕ} {i : Input n} (hi : h ≤ (π i).val) (b : Bool)
    (x y : Bits n) : merge π h (Function.update x i b) y = merge π h x y := by
  funext j
  simp only [merge]
  split
  · next hj =>
    have hne : j ≠ i := fun e => by subst e; omega
    rw [Function.update_of_ne hne]
  · rfl

theorem merge_succ (π : Order n) {h : ℕ} (hh : h < 2*n) (x y : Bits n) :
    merge π (h+1) x y = merge π h x (Function.update y (π.symm ⟨h,hh⟩) (x (π.symm ⟨h,hh⟩))) := by
  funext j
  simp only [merge]
  by_cases he : j = π.symm ⟨h,hh⟩
  · subst he
    simp
  have hv : (π j).val ≠ h := fun e => he (by rw [Equiv.eq_symm_apply]; exact Fin.ext e)
  rw [Function.update_of_ne he]
  split <;> split <;> first | rfl | omega

theorem residual_zero (π : Order n) (f : Bits n → Prop) (x : Bits n) :
    residual π f 0 x = f := by
  funext y
  simp [residual,merge_zero]

theorem residual_succ (π : Order n) (f : Bits n → Prop) {h : ℕ} (hh : h < 2*n) (x : Bits n)
    (b : Bool) :
    residual π f (h+1) (Function.update x (π.symm ⟨h,hh⟩) b) =
      fixBit (residual π f h x) (π.symm ⟨h,hh⟩) b := by
  funext y
  simp only [residual,fixBit]
  rw [merge_succ π hh,Function.update_self,merge_update π (by simp) b]

theorem residual_full (π : Order n) (f : Bits n → Prop) {h : ℕ} (hh : 2*n ≤ h) (x : Bits n) :
    residual π f h x = fun _ => f x := by
  funext y
  simp [residual,merge_full π hh]

theorem residual_mem (π : Order n) (f : Bits n → Prop) (h : ℕ) (x : Bits n) :
    residual π f h x ∈ residuals π f h :=
  mem_image_of_mem _ (mem_univ _)

theorem fixBit_mem {π : Order n} {f : Bits n → Prop} {h : ℕ} (hh : h < 2*n)
    {g : Bits n → Prop} (hg : g ∈ residuals π f h) (b : Bool) :
    fixBit g (π.symm ⟨h,hh⟩) b ∈ residuals π f (h+1) := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hg
  rw [← residual_succ π f hh x b]
  exact residual_mem _ _ _ _

theorem residuals_zero (π : Order n) (f : Bits n → Prop) : residuals π f 0 = {f} := by
  ext g
  simp only [residuals,mem_image,mem_univ,true_and,mem_singleton,residual_zero]
  exact ⟨fun ⟨_,h⟩ => h.symm,fun h => ⟨fun _ => false,h.symm⟩⟩

/-- Each residual splits into at most two at the next cut. -/
theorem residuals_succ_card (π : Order n) (f : Bits n → Prop) (h : ℕ) :
    (residuals π f (h+1)).card ≤ 2 * (residuals π f h).card := by
  by_cases hh : h < 2*n
  · let i := π.symm ⟨h,hh⟩
    have hs : residuals π f (h+1) ⊆
        (residuals π f h ×ˢ (univ : Finset Bool)).image (fun p => fixBit p.1 i p.2) := by
      intro g hg
      obtain ⟨x,_,rfl⟩ := mem_image.mp hg
      refine mem_image.mpr ⟨(residual π f h x,x i),mem_product.mpr
        ⟨residual_mem _ _ _ _,mem_univ _⟩,?_⟩
      change fixBit (residual π f h x) i (x i) = residual π f (h+1) x
      rw [← residual_succ π f hh x (x i),Function.update_eq_self]
    calc (residuals π f (h+1)).card ≤ _ := card_le_card hs
      _ ≤ (residuals π f h ×ˢ (univ : Finset Bool)).card := card_image_le
      _ = 2 * (residuals π f h).card := by rw [card_product,card_univ,Fintype.card_bool,mul_comm]
  have he : residuals π f (h+1) = residuals π f h := by
    unfold residuals
    congr 1
    funext x
    rw [residual_full π f (by omega),residual_full π f (by omega)]
  rw [he]
  omega

theorem residuals_card_le_pow (π : Order n) (f : Bits n → Prop) (h : ℕ) :
    (residuals π f h).card ≤ 2^h := by
  induction h with
  | zero => simp [residuals_zero]
  | succ h ih =>
    rw [pow_succ]
    exact (residuals_succ_card π f h).trans (by omega)

/-- At the end only the two constant functions remain. -/
theorem residuals_full_card (π : Order n) (f : Bits n → Prop) {h : ℕ} (hh : 2*n ≤ h) :
    (residuals π f h).card ≤ 2 := by
  have hs : residuals π f h ⊆ {fun _ => True,fun _ => False} := by
    intro g hg
    obtain ⟨x,_,rfl⟩ := mem_image.mp hg
    rw [residual_full π f hh]
    by_cases hx : f x
    · simp [hx]
    simp [hx]
  exact (card_le_card hs).trans (card_insert_le _ _)

/-! ### The residual diagram -/

/-- One node per residual at each level `0,…,2n`. -/
abbrev RNode (π : Order n) (f : Bits n → Prop) :=
  Σ h : Fin (2*n+1), {g // g ∈ residuals π f h}

theorem root_mem (π : Order n) (f : Bits n → Prop) :
    f ∈ residuals π f ((⟨0,by omega⟩ : Fin (2*n+1)) : ℕ) := by
  rw [residuals_zero]
  exact mem_singleton_self f

/-- The child of a node. Terminal nodes point to themselves. -/
def rchild {π : Order n} {f : Bits n → Prop} (s : RNode π f) (b : Bool) : RNode π f :=
  if hs : s.1.val < 2*n then
    ⟨⟨s.1.val+1,by omega⟩,fixBit s.2.val (π.symm ⟨s.1.val,hs⟩) b,fixBit_mem hs s.2.prop b⟩
  else s

def rquery {π : Order n} {f : Bits n → Prop} (s : RNode π f) : Option (Input n) :=
  if hs : s.1.val < 2*n then some (π.symm ⟨s.1.val,hs⟩) else none

theorem stage_rquery {π : Order n} {f : Bits n → Prop} (s : RNode π f) :
    stage π (rquery s) = s.1.val := by
  have := s.1.isLt
  unfold rquery
  split
  · simp [stage]
  simp only [stage]
  omega

/-- The quotient diagram: a node is a level together with a residual at that level. -/
def residualOBDD (π : Order n) (f : Bits n → Prop) : OBDD π (RNode π f) where
  root := ⟨⟨0,by omega⟩,f,root_mem π f⟩
  query := rquery
  child := rchild
  output s := s.2.val (fun _ => false)
  ordered := by
    intro s i b hq
    unfold rquery at hq
    split at hq
    · next hs =>
      obtain rfl := Option.some.inj hq
      rw [stage_rquery]
      unfold rchild
      simp [hs]
    · exact absurd hq (by simp)

theorem residualOBDD_eval (π : Order n) (f : Bits n → Prop) (y : Bits n) :
    ∀ s : RNode π f, (residualOBDD π f).eval s y ↔ s.2.val y := by
  suffices h : ∀ m (s : RNode π f), 2*n - s.1.val = m →
      ((residualOBDD π f).eval s y ↔ s.2.val y) from fun s => h _ s rfl
  intro m
  induction m with
  | zero =>
    intro s hm
    have hl := s.1.isLt
    have hs : ¬ s.1.val < 2*n := by omega
    obtain ⟨x,_,hx⟩ := mem_image.mp s.2.prop
    rw [OBDD.eval]
    split
    · change s.2.val (fun _ => false) ↔ _
      rw [← hx,residual_full π f (by omega)]
    · next i hq =>
      exfalso
      change rquery s = _ at hq
      simp [rquery,hs] at hq
  | succ m ih =>
    intro s hm
    have hs : s.1.val < 2*n := by omega
    rw [OBDD.eval]
    split
    · next hq =>
      change rquery s = _ at hq
      simp [rquery,hs] at hq
    · next i hq =>
      change rquery s = _ at hq
      simp only [rquery,hs,dite_true,Option.some.injEq] at hq
      subst hq
      change (residualOBDD π f).eval (rchild s (y (π.symm ⟨s.1.val,hs⟩))) y ↔ _
      rw [ih _ (by simp [rchild,hs]; omega)]
      unfold rchild
      rw [dite_eq_left hs]
      simp [fixBit]

/-- The residual diagram computes `f`. -/
theorem residualOBDD_root (π : Order n) (f : Bits n → Prop) (x : Bits n) :
    (residualOBDD π f).eval (residualOBDD π f).root x ↔ f x :=
  residualOBDD_eval π f x _

/-- Its size is the total number of residuals over all levels. -/
theorem residualOBDD_card (π : Order n) (f : Bits n → Prop) :
    Fintype.card (RNode π f) = ∑ h ∈ range (2*n+1), (residuals π f h).card := by
  rw [Fintype.card_sigma,← Fin.sum_univ_eq_sum_range]
  simp

/-- The residual diagram queries every variable, one level at a time. -/
theorem residualOBDD_levelled (π : Order n) (f : Bits n → Prop) :
    (residualOBDD π f).Levelled := by
  refine ⟨stage_rquery _,fun s i b hq => ?_⟩
  change rquery s = _ at hq
  change stage π (rquery (rchild s b)) = _
  unfold rquery at hq
  split at hq
  · next hs =>
    obtain rfl := Option.some.inj hq
    rw [stage_rquery]
    simp [rchild,hs]
  · exact absurd hq (by simp)

/-! ### The middle bit as a function of the input bits -/

/-- Read the two words back from an assignment of the input bits. -/
def decode (w : Bits n) : Pair :=
  ((univ.filter fun i : Fin n => w (.inl i) = true).map Fin.valEmbedding,
   (univ.filter fun i : Fin n => w (.inr i) = true).map Fin.valEmbedding)

/-- Bit `n-1` of the product, as a Boolean function of the `2n` input bits. -/
def middle (n : ℕ) (w : Bits n) : Prop := productBit (n-1) (decode w)

theorem decode_mem (w : Bits n) : decode w ∈ space n := by
  refine mem_product.mpr ⟨mem_powerset.mpr ?_,mem_powerset.mpr ?_⟩ <;>
  · intro j hj
    obtain ⟨i,_,rfl⟩ := mem_map.mp hj
    exact mem_range.mpr i.isLt

theorem bits_decode (w : Bits n) : bits n (decode w) = w := by
  funext i
  cases i with
  | inl i => simp [bits,decode,Fin.val_inj]
  | inr i => simp [bits,decode,Fin.val_inj]

private theorem decode_word {x : Word} (hx : x ⊆ range n) :
    (univ.filter fun i : Fin n => decide (i.val ∈ x) = true).map Fin.valEmbedding = x := by
  ext j
  simp only [mem_map,mem_filter,mem_univ,true_and,decide_eq_true_eq,Fin.valEmbedding_apply]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact hi
  intro hj
  exact ⟨⟨j,mem_range.mp (hx hj)⟩,hj,rfl⟩

theorem decode_bits {z : Pair} (hz : z ∈ space n) : decode (bits n z) = z := by
  obtain ⟨hx,hy⟩ := mem_product.mp hz
  exact Prod.ext (decode_word (mem_powerset.mp hx)) (decode_word (mem_powerset.mp hy))

theorem middle_bits {z : Pair} (hz : z ∈ space n) : middle n (bits n z) ↔ productBit (n-1) z := by
  rw [middle,decode_bits hz]

/-- A row is the residual read through the encoding of completions. -/
theorem row_eq_residual (hn : 1 ≤ n) (π : Order n) (h : ℕ) {z : Pair} (hz : z ∈ space n) :
    row n (left π h) (right π h) z = fun b => residual π (middle n) h (bits n z) (bits n b) := by
  funext b
  change high (product n (combined π h z b)) = _
  rw [high_iff hn,residual,← combined_bits,middle_bits (combined_mem π h hz b)]

theorem residual_eq_row (hn : 1 ≤ n) (π : Order n) (h : ℕ) (x : Bits n) :
    residual π (middle n) h x = fun y => row n (left π h) (right π h) (decode x) (decode y) := by
  rw [row_eq_residual hn π h (decode_mem x)]
  funext y
  simp only [bits_decode]

/-- For the middle bit the rows of the earlier preprint are exactly the residuals. -/
theorem rows_card_eq (hn : 1 ≤ n) (π : Order n) (h : ℕ) :
    (rows n (left π h) (right π h)).card = (residuals π (middle n) h).card := by
  apply le_antisymm
  · have hs : rows n (left π h) (right π h) ⊆
        (residuals π (middle n) h).image (fun g b => g (bits n b)) := by
      intro r hr
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
      rw [row_eq_residual hn π h hz]
      exact mem_image_of_mem _ (residual_mem _ _ _ _)
    exact (card_le_card hs).trans card_image_le
  have hs : residuals π (middle n) h ⊆
      (rows n (left π h) (right π h)).image (fun r y => r (decode y)) := by
    intro g hg
    obtain ⟨x,_,rfl⟩ := mem_image.mp hg
    rw [residual_eq_row hn π h]
    exact mem_image_of_mem _ (mem_image_of_mem _ (decode_mem x))
  exact (card_le_card hs).trans card_image_le

/-- Rows at most double from one cut to the next, in every order. -/
theorem rows_succ_card (hn : 1 ≤ n) (π : Order n) (h : ℕ) :
    (rows n (left π (h+1)) (right π (h+1))).card ≤ 2 * (rows n (left π h) (right π h)).card := by
  rw [rows_card_eq hn,rows_card_eq hn]
  exact residuals_succ_card π _ h

/-- The prefix count: at most `2^h` rows after `h` queries, in every order. -/
theorem rows_card_le_pow (hn : 1 ≤ n) (π : Order n) (h : ℕ) :
    (rows n (left π h) (right π h)).card ≤ 2^h := by
  rw [rows_card_eq hn]
  exact residuals_card_le_pow π _ h

theorem rows_full_card (hn : 1 ≤ n) (π : Order n) {h : ℕ} (hh : 2*n ≤ h) :
    (rows n (left π h) (right π h)).card ≤ 2 := by
  rw [rows_card_eq hn]
  exact residuals_full_card π _ hh

/-- The residual diagram for the middle bit. -/
theorem middleOBDD_computes (π : Order n) : (residualOBDD π (middle n)).Computes (n-1) :=
  fun _ hz => (residualOBDD_root π _ _).trans (middle_bits hz)

theorem middleOBDD_card (hn : 1 ≤ n) (π : Order n) :
    Fintype.card (RNode π (middle n)) =
      ∑ h ∈ range (2*n+1), (rows n (left π h) (right π h)).card := by
  rw [residualOBDD_card]
  exact sum_congr rfl fun h _ => (rows_card_eq hn π h).symm

end SixFifths
