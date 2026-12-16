module

public import ExposureGame

/-! Batch reads and repeated columns. We count the completions on the
whole cube, even when the candidate has no compatible input. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

variable {I : Type} {h a d k : ℕ}

theorem batch (p : Finset I) (b : Test I)
    (hb : ∀ x : Bits I, ∃ g, Reads I d g ∧ ∀ z : Bits I, (∀ i ∈ p, z i = x i) → g z = b z) :
    Reads I (p.card + d) b := by
  induction p using Finset.induction_on generalizing b with
  | empty =>
    obtain ⟨g,hg,e⟩ := hb (fun _ => false)
    have : g = b := funext fun z => e z (by simp)
    simpa [this] using hg
  | @insert i p hi ih =>
    let sub := fun c (x : Bits I) => b (Function.update x i c)
    have ht (c : Bool) : Reads I (p.card + d) (sub c) := by
      apply ih
      intro x
      obtain ⟨g,hg,e⟩ := hb (Function.update x i c)
      refine ⟨fun z => g (Function.update z i c),?_,?_⟩
      · clear e ih hb
        induction hg with
        | stop => exact .stop _ _
        | @ask m j u v _ _ hu hv =>
          by_cases hj : j = i
          · subst j
            simp only [Function.update_self]
            cases c
            · exact hv.pad (by omega)
            exact hu.pad (by omega)
          simp only [Function.update_of_ne hj]
          exact .ask j _ _ hu hv
      intro z hz
      apply e
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · simp
      have hji : j ≠ i := by rintro rfl; contradiction
      simp only [Function.update_of_ne hji,hz j hj]
    have eq : (fun x => if x i then sub true x else sub false x) = b := by
      funext x
      cases he : x i <;> simp only [sub,Bool.false_eq_true,ite_false,ite_true] <;>
        rw [← he,Function.update_eq_self]
    rw [card_insert_of_notMem hi,Nat.add_right_comm]
    exact eq ▸ Reads.ask i _ _ (ht true) (ht false)

theorem on_set (p : Finset I) (b : Test I)
    (hb : ∀ x z, (∀ i ∈ p, z i = x i) → b z = b x) : Reads I p.card b := by
  exact batch (d := 0) p b (fun x => ⟨fun _ => b x,.stop _ _,fun z hz => (hb x z hz).symm⟩)

def equalOn (t : Finset I) (z : Bits I) := ∃ c : Bool, ∀ i ∈ t, z i = c

theorem equal_congr (t : Finset I) (x z : Bits I) (hz : ∀ i ∈ t, z i = x i) :
    equalOn t z ↔ equalOn t x := by
  unfold equalOn
  exact exists_congr fun _ => forall_congr' fun i => forall_congr' fun hi => by rw [hz i hi]

variable [Fintype I]

theorem repeated (hl : (h-1)*2^a < Fintype.card I) (hp : 0 < h)
    (rows : Finset (Bits I)) (hr : rows.card ≤ a) :
    ∃ t : Finset I, t.card = h ∧ ∀ z ∈ rows, equalOn t z := by
  let col := fun i (z : ↥rows) => z.val i
  have hx : ∃ c : ↥rows → Bool, h ≤ (univ.filter (fun i => col i = c)).card := by
    by_contra! hbad
    have hc := card_le_mul_card_image_of_maps_to (s := (univ : Finset I))
      (t := univ) (f := col) (fun _ _ => mem_univ _) (h-1) (fun c _ => by
        have := hbad c; omega)
    rw [card_univ,card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] at hc
    exact hl.not_ge (hc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hr)))
  obtain ⟨c,hc⟩ := hx
  obtain ⟨t,ht,he⟩ := exists_subset_card_eq hc
  refine ⟨t,he,fun z hz => ⟨c ⟨z,hz⟩,fun i hi => ?_⟩⟩
  exact congrFun (mem_filter.mp (ht hi)).2 ⟨z,hz⟩

theorem equal_count (t : Finset I) (hc : Fintype.card I = k+t.card) :
    (univ.filter (equalOn t)).card ≤ 2 * 2^k := by
  let f := fun (w : Bool × Bits ↥(univ \ t)) (i : I) =>
    if h : i ∈ univ \ t then w.2 ⟨i,h⟩ else w.1
  have hs : univ.filter (equalOn t) ⊆ univ.image f := by
    intro z hz
    obtain ⟨c,he⟩ := (mem_filter.mp hz).2
    refine mem_image.mpr ⟨(c,fun i => z i.val),mem_univ _,?_⟩
    funext i
    by_cases hi : i ∈ t
    · simp [f,hi,he i hi]
    simp [f,hi]
  refine (card_le_card hs).trans (card_image_le.trans ?_)
  rw [card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
    card_sdiff_of_subset (subset_univ _),card_univ,hc,Nat.add_sub_cancel]

end Exposure
