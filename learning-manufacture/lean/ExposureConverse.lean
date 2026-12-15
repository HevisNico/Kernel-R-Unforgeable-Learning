module

public import ExposureColumns

/-! The repeated-column test after a fixed prefix, with no conditioning
on the value of the function. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

variable {I J Y : Type} {h k a d : ℕ}

theorem Reads.reindex (ι : J → I) {g : Test J} (hg : Reads J h g) :
    Reads I h (fun x => g (x ∘ ι)) := by
  induction hg with
  | stop => exact .stop _ _
  | ask j _ _ _ _ ha hb => exact .ask (ι j) _ _ ha hb

variable [DecidableEq I] [Fintype I]

def proj (s : Finset I) (x : Bits I) : Bits ↥s := fun i => x i.val

def zero (s : Finset I) (x : Bits I) := freeze s x (fun _ => false)

open ProbeBounds in
theorem fill_avg (s : Finset I) (f : Bits I → ℝ) :
    (𝔼 x, f x) = 𝔼 x, 𝔼 z : Bits ↥s, f (fill s x z) := by
  let e : Equiv.Perm (Bits I × Bits ↥s) := Function.Involutive.toPerm
    (fun p => (fill s p.1 p.2,proj s p.1)) (by
      rintro ⟨x,z⟩
      apply Prod.ext
      · funext i; by_cases h : i ∈ s <;> simp [fill,proj,h]
      funext i; simp [fill,proj])
  have eq := Fintype.expect_equiv e (fun p => f (fill s p.1 p.2)) (fun p => f p.1)
    (fun _ => rfl)
  rw [← univ_product_univ,expect_product,expect_product] at eq
  simpa using eq.symm

omit [Fintype I] in
theorem zero_same (s : Finset I) (x : Bits I) (z : Bits ↥s) :
    zero s (ProbeBounds.fill s x z) = zero s x := by
  funext i
  by_cases hi : i ∈ s <;> simp [zero,freeze,hi,ProbeBounds.fill]

omit [Fintype I] in
theorem restored (s : Finset I) (x : Bits I) :
    ProbeBounds.fill s (zero s x) (proj s x) = x := by
  funext i
  by_cases hi : i ∈ s <;> simp [zero,freeze,hi,ProbeBounds.fill,proj]

theorem after_prefix (s : Finset I) (b : Bits I → Test ↥s) (hb : ∀ v, Reads ↥s h (b v)) :
    Reads I ((univ \ s).card + h) (fun x => b (zero s x) (proj s x)) := by
  apply batch
  intro x
  refine ⟨_,Reads.reindex (fun i : ↥s => i.val) (hb (zero s x)),fun z hz => ?_⟩
  have he : zero s z = zero s x := by
    funext i
    by_cases hi : i ∈ s
    · simp [zero,freeze,hi]
    simp [zero,freeze,hi,hz i (by simp [hi])]
  rw [he]; rfl

variable [Fintype Y] [Nonempty Y]

omit [DecidableEq I] in
theorem columns (f : Bits I → Y) (hk : Fintype.card I = k+d)
    (hd : h ≤ d) (hl : (h-1)*2^a < k+h) (hp : 0 < h) :
    ∃ b : Y → Test I, (∀ y, Reads I d (b y)) ∧ (∀ x, b (f x) x = true) ∧
      1 - budget k h a (Fintype.card Y) ≤ gap f b := by
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq (s := (univ : Finset I))
    (n := k+h) (by rw [card_univ,hk]; omega)
  let tab := fun v z => f (ProbeBounds.fill s v z)
  choose b hb ht he using fun v =>
    local_test (tab v) (show Fintype.card ↥s = k+h by rwa [Fintype.card_coe]) hl hp
  let B := fun y x => b (zero s x) y (proj s x)
  have hc : (univ \ s).card + h = d := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,hk,hs]; omega
  have tr (x) : B (f x) x = true := by
    simpa only [B,tab,restored] using ht (zero s x) (proj s x)
  refine ⟨B,fun y => hc ▸ after_prefix s (fun v => b v y) (fun v => hb v y),tr,?_⟩
  rw [gap_eq]
  simp only [tr,flag,ite_true,Fintype.expect_const]
  apply sub_le_sub_left
  rw [fill_avg s]
  refine le_trans ?_ (Fintype.expect_const (ι := Bits I) _).le
  apply expect_le_expect
  intro x _
  have ep (z : Bits ↥s) : proj s (ProbeBounds.fill s x z) = z := by
    funext i; simp [proj,ProbeBounds.fill]
  simp only [B,zero_same,ep]
  change (𝔼 z : Bits ↥s, 𝔼 y, flag (b (zero s x) y z)) ≤ _
  convert he (zero s x) using 2
  congr 1
  exact Subsingleton.elim _ _

omit [DecidableEq I] in
theorem converse {f : Bits I → Y} {ε : ℝ} (hf : Secure d f ε)
    (hk : Fintype.card I = k+d) (hd : h ≤ d) (hl : (h-1)*2^a < k+h) (hp : 0 < h) :
    1 - budget k h a (Fintype.card Y) ≤ ε := by
  obtain ⟨b,hb,_,hc⟩ := columns f hk hd hl hp
  exact hc.trans ((le_abs_self _).trans (hf _ hb))

end Exposure
