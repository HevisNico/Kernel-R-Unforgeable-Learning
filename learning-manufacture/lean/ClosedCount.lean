module

public import PinnedCount

/-! # Closed subhosts with few uncancelled products

Freeze all product endpoints. Each new vertex among the parity slots
must be used at least twice. Encoding the set of such vertices without
order saves a factorial in the count.
-/

@[expose] public section
noncomputable section
namespace BooleanQuadratic.TriSum
open Fibre Filter Topology
open scoped Classical
variable {n m s : ℕ}

def endpoints (f : Products n s) :=
  Finset.univ.image (Prod.fst ∘ f) ∪ Finset.univ.image (Prod.snd ∘ f)

def fresh (H : FiveHost n s) :=
  Finset.univ.image (pivot H) \ endpoints (ends H)

lemma fresh_bound (H : FiveHost n s) (h : ClosedRows H) : (fresh H).card ≤ 2*s := by
  have he (j) (hj : j ∈ fresh H) :
      2 ≤ ∑ _p ∈ Finset.univ.filter (fun p => pivot H p = j), (1:ℕ) := by
    obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨⟨i,a⟩,_,ha⟩ := Finset.mem_image.mp hm
    have hi := h i
    unfold privateAt at hi
    push Not at hi
    obtain ⟨l,hl,b,hb⟩ := hi a
    have hu : H l b = j := hb.trans ha
    cases b with
    | inl c =>
      simp only [Finset.sum_const,smul_eq_mul,mul_one]
      exact Finset.one_lt_card.mpr
        ⟨(l,c),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩,
          (i,a),Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,fun e => hl (congrArg Prod.fst e)⟩
    | inr c =>
      exfalso
      apply hn
      fin_cases c
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨l,Finset.mem_univ _,hu⟩)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l,Finset.mem_univ _,hu⟩)
  have he' := Finset.sum_le_sum he
  rw [Finset.sum_fiberwise_eq_sum_filter,Finset.sum_const,Finset.sum_const,
    smul_eq_mul,smul_eq_mul,mul_one] at he'
  have hu := he'.trans (Finset.card_filter_le _ _)
  rw [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hu
  omega

def Pinned (T : Finset (Fin n)) (H : FiveHost n s) :=
  ClosedRows H ∧ Repeats T (ends H)

abbrev ProductData (T : Finset (Fin n)) (s : ℕ) := {f : Products n s // Repeats T f}

lemma recover {H G : FiveHost n s} (he : ends H = ends G) (hp : pivot H = pivot G) :
    H = G := by
  funext i
  apply DFunLike.ext
  rintro (a|a)
  · exact congrFun hp (i,a)
  fin_cases a
  · exact congrArg Prod.fst (congrFun he i)
  exact congrArg Prod.snd (congrFun he i)

lemma crude (T : Finset (Fin n)) :
    Fintype.card {H : FiveHost n s // Pinned T H} ≤
      Fintype.card (ProductData T s) * n^(3*s) := by
  let f := fun H : {H : FiveHost n s // Pinned T H} =>
    ((⟨ends H.val,H.property.2⟩ : ProductData T s),pivot H.val)
  have hf : Function.Injective f := by
    intro H G h
    exact Subtype.ext (recover (congrArg Subtype.val (congrArg Prod.fst h)) (congrArg Prod.snd h))
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,mul_comm s 3] using
    Fintype.card_le_of_injective f hf

def available (f : Products n s) (B : Boxes (2*s) n) :=
  endpoints f ∪ Finset.univ.image (enumerate B)

lemma available_bound (f : Products n s) (B : Boxes (2*s) n) :
    (available f B).card ≤ 4*s := by
  have h : (endpoints f).card ≤ 2*s := by
    unfold endpoints
    rw [two_mul]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_) <;>
      exact Finset.card_image_le.trans (by simp)
  have he := (Finset.card_union_le (endpoints f) (Finset.univ.image (enumerate B))).trans
    (Nat.add_le_add h Finset.card_image_le)
  rw [Finset.card_univ,Fintype.card_fin] at he
  unfold available
  omega

lemma pack_labels (hn : 2*s ≤ n) (H : FiveHost n s) (hc : ClosedRows H) :
    ∃ B : Boxes (2*s) n, ∀ p, pivot H p ∈ available (ends H) B := by
  obtain ⟨V,hV,_,he⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ _) (fresh_bound H hc) (by simpa using hn)
  let B : Boxes (2*s) n := ⟨↑V,by simpa using he⟩
  refine ⟨B,fun p => ?_⟩
  by_cases h : pivot H p ∈ endpoints (ends H)
  · exact Finset.mem_union_left _ h
  have hu : pivot H p ∈ V := hV (Finset.mem_sdiff.mpr
    ⟨Finset.mem_image_of_mem _ (Finset.mem_univ p),h⟩)
  let z : B.val := ⟨pivot H p,hu⟩
  exact Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨(order B).symm z,Finset.mem_univ _,congrArg Subtype.val ((order B).apply_symm_apply z)⟩)

lemma fine (T : Finset (Fin n)) (hn : 2*s ≤ n) :
    Fintype.card {H : FiveHost n s // Pinned T H} ≤
      Fintype.card (ProductData T s) * (Fintype.card (Boxes (2*s) n) * (4*s)^(3*s)) := by
  choose B hB using fun H : {H : FiveHost n s // Pinned T H} =>
    pack_labels hn H.val H.property.1
  have hex (f : Products n s) (b : Boxes (2*s) n) :
      Nonempty (↥(available f b) ↪ Fin (4*s)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin,Fintype.card_coe]
    exact available_bound _ _
  let a := fun f b => Classical.choice (hex f b)
  let code := fun (f : Products n s) (b : Boxes (2*s) n) (j : Fin n) =>
    if h : j ∈ available f b then (a f b ⟨j,h⟩).val else 0
  let g := fun H : {H : FiveHost n s // Pinned T H} =>
    ((⟨ends H.val,H.property.2⟩ : ProductData T s),B H,
      fun p => a (ends H.val) (B H) ⟨pivot H.val p,hB H p⟩)
  have hg : Function.Injective g := by
    intro H G h
    have he : ends H.val = ends G.val := congrArg (fun z => z.1.val) h
    have hb : B H = B G := congrArg (fun z => z.2.1) h
    apply Subtype.ext
    apply recover he
    funext p
    have hu : code (ends H.val) (B H) (pivot H.val p) =
        code (ends G.val) (B G) (pivot G.val p) := by
      simp only [code,dite_eq_left (hB H p),dite_eq_left (hB G p)]
      exact congrArg (fun z => (z.2.2 p).val) h
    have hm := hB H p
    rw [he,hb] at hu hm
    simp only [code,dite_eq_left hm,dite_eq_left (hB G p)] at hu
    exact congrArg Subtype.val ((a _ _).injective (Fin.ext hu))
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,mul_comm s 3] using
    Fintype.card_le_of_injective g hg

lemma labels_cost (T : Finset (Fin n)) (hs : 0 < s) :
    (Fintype.card {H : FiveHost n s // Pinned T H} : ℝ) ≤
      Fintype.card (ProductData T s) * (256*(n:ℝ)^2*s)^s := by
  by_cases hn : 2*s ≤ n
  · refine (Nat.cast_le.mpr (fine T hn)).trans ?_
    push_cast
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h := boxes_bound (2*s) n (by omega)
    rw [Nat.cast_mul,Nat.cast_ofNat] at h
    refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
    rw [pow_mul,pow_mul,← mul_pow]
    congr 1
    field_simp
    ring
  refine (Nat.cast_le.mpr (crude (s := s) T)).trans ?_
  push_cast
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [pow_mul]
  have h : (n:ℝ) ≤ 256*s := by exact_mod_cast (show n ≤ 256*s by omega)
  apply pow_le_pow_left₀ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (n:ℝ))]

lemma pinned_count (T : Finset (Fin n)) (ht : T.card^2 ≤ s) (hs : 0 < s) (hn : s ≤ n^2) :
    (Fintype.card {H : FiveHost n s // Pinned T H} : ℝ) ≤
      (128 * s * (n:ℝ)^2 * Real.sqrt ((n:ℝ)^3))^s := by
  let N := (Fintype.card {H : FiveHost n s // Pinned T H} : ℝ)
  let P := (Fintype.card (ProductData T s) : ℝ)
  let X := (8*n*Real.sqrt s : ℝ)^s
  have hx : P ≤ X := product_count T ht hn
  have hf : N ≤ X * (256*(n:ℝ)^2*s)^s :=
    (labels_cost T hs).trans (mul_le_mul_of_nonneg_right hx (by positivity))
  have hg : N ≤ X * ((n:ℝ)^3)^s := by
    refine (Nat.cast_le.mpr (crude (s := s) T)).trans ?_
    push_cast
    rw [pow_mul]
    exact mul_le_mul_of_nonneg_right hx (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq]
  refine (mul_le_mul hf hg (by unfold N; positivity) (by unfold X; positivity)).trans_eq ?_
  unfold X
  rw [← mul_pow,← mul_pow,← mul_pow,← pow_mul,mul_comm s 2,pow_mul]
  congr 1
  rw [mul_mul_mul_comm,← sq,mul_pow,Real.sq_sqrt (by positivity),mul_pow _ (Real.sqrt ((n:ℝ)^3)),
    Real.sq_sqrt (by positivity)]
  ring

end BooleanQuadratic.TriSum
