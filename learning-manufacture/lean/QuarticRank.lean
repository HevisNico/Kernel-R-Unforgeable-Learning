module

public import ProbePolar

/-! From simultaneous rank on two coordinate blocks to the quartic box estimate. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Quartic
open scoped BigOperators Classical symmDiff
open Cubic (support mask)
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] {b k : ℕ}

def dir (i j : Panel I b) (t : I) : F :=
  (if t ∈ i.val then 1 else 0) - (if t ∈ j.val then 1 else 0)

theorem dir_support (i j : Panel I b) :
    support (dir (F := F) i j) = i.val ∆ j.val := by
  ext t
  rw [support,Finset.mem_filter]
  by_cases a : t ∈ i.val <;> by_cases c : t ∈ j.val <;>
    simp [dir,a,c,Finset.mem_symmDiff]

theorem sparse (i j : Panel I b) : (i.val ∆ j.val).card ≤ 2*b := by
  have sub : i.val ∆ j.val ⊆ i.val ∪ j.val := by
    intro t ht
    simp only [Finset.mem_symmDiff] at ht
    exact Finset.mem_union.mpr (ht.imp And.left And.left)
  exact (Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans_eq (by rw [Panel.size,Panel.size,two_mul]))

def mixed (C : Tensor I F) (v w : I → F) (U W : Finset I) :
    (I → F) →ₗ[F] (I → F) →ₗ[F] F :=
  LinearMap.mk₂ F (fun u z => polar C v w (mask U u) (mask W z))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

def Strong (C : Tensor I F) (k : ℕ) :=
  ∀ v w : I → F, (support v).Nonempty → (support w).Nonempty →
    support v ≠ support w → (support v).card ≤ 4*k → (support w).card ≤ 4*k →
    ∀ U W : Finset I, U.card = 4*k → W.card = 4*k → Disjoint U W →
      Disjoint U (support v ∪ support w) → Disjoint W (support v ∪ support w) →
      2*k ≤ Module.finrank F (mixed C v w U W).range

omit [Fintype I] in
theorem blocks {S D : Finset I} (big : 8*k+4*b ≤ S.card) (few : D.card ≤ 4*b) :
    ∃ U ⊆ S, ∃ W ⊆ S, U.card = 4*k ∧ W.card = 4*k ∧ Disjoint U W ∧
      Disjoint U D ∧ Disjoint W D := by
  have inter : (S ∩ D).card ≤ D.card := Finset.card_le_card Finset.inter_subset_right
  have h := Finset.card_sdiff_add_card_inter S D
  obtain ⟨U,su,e⟩ := Finset.exists_subset_card_eq (show 4*k ≤ (S \ D).card by omega)
  have size := Finset.card_sdiff_of_subset su
  obtain ⟨W,sw,g⟩ := Finset.exists_subset_card_eq (show 4*k ≤ ((S \ D) \ U).card by omega)
  have sw' := sw.trans Finset.sdiff_subset
  have apart (V : Finset I) (s : V ⊆ S \ D) : Disjoint V D :=
    Finset.disjoint_left.mpr fun _ hi => (Finset.mem_sdiff.mp (s hi)).2
  exact ⟨U,su.trans Finset.sdiff_subset,W,sw'.trans Finset.sdiff_subset,e,g,
    Finset.disjoint_left.mpr fun _ hi hj => (Finset.mem_sdiff.mp (sw hj)).2 hi,
    apart U su,apart W sw'⟩

theorem as_inc (g : (I → F) → F) (i j r s : Panel I b) (x : I → F) :
    difference g (i,j,r,s) x =
      inc (dir r s) (inc (dir i j) g) (x + shift j s) := by
  have left (l : Panel I b) : x + shift j l + dir i j = x + shift i l := by
    funext t
    simp only [Pi.add_apply,shift,dir]
    abel
  have right : x + shift j s + dir r s = x + shift j r := by
    funext t
    simp only [Pi.add_apply,shift,dir]
    abel
  simp only [difference,inc,right,left]

omit [Fintype I] in
theorem move {S U : Finset I} (su : U ⊆ S) (x y z u : I → F) :
    replace S x (y+mask U u) + z = replace S x y + z + mask U u := by
  rw [add_right_comm _ z]
  congr 1
  funext t
  by_cases h : t ∈ U
  · simp [replace,mask,h,su h]
  simp [replace,mask,h]

theorem mixed_eq (C : Tensor I F) (i j r s : Panel I b) {S U W : Finset I}
    (su : U ⊆ S) (sw : W ⊆ S) (x u y z : I → F) :
    let g := fun t => difference (form C) (i,j,r,s) (replace S x t)
    delta g (mask U) u (y + mask W z) - delta g (mask U) u y =
      mixed C (dir i j) (dir r s) U W u z := by
  simp only [delta,as_inc,move su,move sw]
  exact constant C (dir i j) (dir r s) (mask U u) (mask W z) (replace S x y + shift j s)

variable [Fintype F] {C : Tensor I F}

theorem difference_bound (χ : AddChar F ℂ) (hχ : χ ≠ 0) (rank : Strong C k)
    (bk : 2*b ≤ 4*k) (q : Quad I b) (ne : ¬ exceptional q)
    (S : Finset I) (big : 8*k+4*b ≤ S.card) (x : I → F) :
    ‖𝔼 y, χ (difference (form C) q (replace S x y))‖ ≤ ((Fintype.card F : ℝ)^k)⁻¹ := by
  obtain ⟨i,j,r,s⟩ := q
  simp only [exceptional,not_or] at ne
  have few : ((i.val ∆ j.val) ∪ (r.val ∆ s.val)).card ≤ 4*b :=
    (Finset.card_union_le _ _).trans ((Nat.add_le_add (sparse i j) (sparse r s)).trans_eq
      (by omega))
  obtain ⟨U,su,W,sw,e,g,dis,hu,hw⟩ := blocks big few
  have h := rank (dir i j) (dir r s)
  rw [dir_support,dir_support] at h
  have test := h (Finset.symmDiff_nonempty.mpr (fun z => ne.1 (Subtype.ext z)))
    (Finset.symmDiff_nonempty.mpr (fun z => ne.2.1 (Subtype.ext z))) ne.2.2
    ((sparse i j).trans bk) ((sparse r s).trans bk) U W e g dis hu hw
  exact rank_bound χ hχ _ _ _ _ (mixed_eq C i j r s su sw x) test

theorem two_tree_of_rank [Nonempty I] (χ : AddChar F ℂ) (hχ : χ ≠ 0) (rank : Strong C k)
    {R B : Tree I F} {m : ℕ} (br : R.bounded) (mr : R.misses m) (bb : B.bounded)
    (mb : B.misses m) (bm : b ≤ m) (mn : m ≤ Fintype.card I) (mp : 0 < m)
    (bk : 2*b ≤ 4*k) (d : ℕ) :
    let n := Fintype.card I
    let M := (n.choose b : ℝ)
    let π := (m.choose b : ℝ) / M
    let ρ := (m:ℝ) / n
    ‖𝔼 x, R.run x * B.run x * χ (form C x)‖^4 ≤
      π⁻¹ ^ 4 * ρ⁻¹ ^ (4*d) * (3 / M + ((↑(8*k+4*b) : ℝ) / n)^d +
        ((Fintype.card F:ℝ)^k)⁻¹) :=
  two_tree_character χ (form C) br mr bb mb bm mn mp (by positivity)
    (difference_bound χ hχ rank bk) d

end ProbeBounds.Quartic
