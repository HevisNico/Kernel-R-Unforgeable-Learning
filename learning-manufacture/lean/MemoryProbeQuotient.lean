import MemoryProbeLift
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Finite.Range

/-!
# From a balanced channel to its permutation quotient

*When can one network certify a memory law for all networks?*, pp. 6–7.
Use the likelihood ratio `L x z y = W(y | x,z) / μ y` on the positive marginal letters.
Two overlap implications, one for each choice of closing edge at a directed corner,
are the local input. They identify the row and column partitions. On the common
partition each letter is the graph of a permutation. Balance forces reciprocal
class masses on this graph, and full coverage forces all masses to be equal.
-/

noncomputable section

namespace MemoryProbe

open Equiv Finset

variable {X Y : Type} [Fintype X]

private theorem positive_entry {A : Type} [Fintype A] {p t : A → ℝ}
    (hp : ∀ a, 0 < p a) (h : ∑ a, p a * t a = 1) : ∃ a, 0 < t a := by
  by_contra! hnone
  have hn : ∑ a, p a * t a ≤ 0 := sum_nonpos fun a _ => mul_nonpos_of_nonneg_of_nonpos
    (hp a).le (hnone a)
  exact zero_lt_one.not_ge (h ▸ hn)

open Classical in
/-- Each row class has mass the reciprocal of the positive likelihood ratio.
The column calculation gives the same number for the other endpoint. -/
private theorem class_masses {Q : Type} (π : X → ℝ) (L : X → X → Y → ℝ)
    (hL : ∀ a b y, 0 ≤ L a b y)
    (hsrc : ∀ a y, ∑ b, π b * L a b y = 1)
    (htgt : ∀ b y, ∑ a, π a * L a b y = 1)
    (f : X → Q) (perm : Y → Perm Q)
    (hsupp : ∀ a b y, 0 < L a b y ↔ perm y (f a) = f b)
    (hrows : ∀ a a', f a = f a' → L a = L a')
    (hcols : ∀ b b', f b = f b' → ∀ u, L u b = L u b')
    (a b : X) (y : Y) (hp : 0 < L a b y) :
    (∑ x, if f x = f a then π x else 0) * L a b y = 1 ∧
    (∑ x, if f x = f b then π x else 0) * L a b y = 1 := by
  have h := (hsupp a b y).mp hp
  constructor
  · rw [sum_mul, ← htgt b y]
    refine sum_congr rfl fun x _ => ?_
    split
    · next hx => rw [hrows x a hx]
    · next hx =>
        have hz : L x b y ≤ 0 := le_of_not_gt fun hpos =>
          hx ((perm y).injective (((hsupp x b y).mp hpos).trans h.symm))
        rw [hz.antisymm (hL x b y), zero_mul, mul_zero]
  · rw [sum_mul, ← hsrc a y]
    refine sum_congr rfl fun x _ => ?_
    split
    · next hx => rw [hcols x b hx a]
    · next hx =>
        have hz : L a x y ≤ 0 := le_of_not_gt fun hpos =>
          hx (((hsupp a x y).mp hpos).symm.trans h)
        rw [hz.antisymm (hL a x y), zero_mul, mul_zero]

open Classical in
/-- The quotient is the range of the map sending a state to its entire row.
Its permutation support is transitive as a set, before any closure argument. -/
theorem permutation_quotient [Fintype Y] [Nonempty X] (π : X → ℝ) (μ : Y → ℝ)
    (L : X → X → Y → ℝ) (hπ : ∀ a, 0 < π a) (hπsum : ∑ a, π a = 1)
    (hμ : ∀ y, 0 < μ y) (hL : ∀ a b y, 0 ≤ L a b y)
    (hrow : ∀ a b, ∑ y, μ y * L a b y = 1)
    (hsrc : ∀ a y, ∑ b, π b * L a b y = 1)
    (htgt : ∀ b y, ∑ a, π a * L a b y = 1)
    (hleft : ∀ a a' b y, 0 < L a b y → 0 < L a' b y → ∀ u, L u a = L u a')
    (hright : ∀ a b b' y, 0 < L a b y → 0 < L a b' y → ∀ u, L b u = L b' u) :
    ∃ (Q : Type) (_ : Fintype Q) (_ : Nonempty Q) (f : X → Q) (perm : Y → Perm Q),
      Function.Surjective f ∧ (∀ a b y, 0 < L a b y ↔ perm y (f a) = f b) ∧
      (∀ a b y, 0 < L a b y → L a b y = Fintype.card Q) ∧
      (∀ z, ∑ a, (if f a = z then π a else 0) = (Fintype.card Q : ℝ)⁻¹) ∧
      ∀ u v, ∃ y, perm y u = v := by
  let Q := Set.range L
  let f : X → Q := Set.rangeFactorization L
  have hsurj : Function.Surjective f := Set.rangeFactorization_surjective
  let : Nonempty Q := ‹Nonempty X›.map f
  let : Fintype Q := Fintype.ofFinite Q
  have entry (a b : X) : ∃ y, 0 < L a b y := positive_entry hμ (hrow a b)
  have rows (a a' : X) (h : f a = f a') : L a = L a' := congrArg Subtype.val h
  have cols (a a' : X) (h : f a = f a') : ∀ u, L u a = L u a' := by
    obtain ⟨y, hy⟩ := entry a a
    exact hleft a a' a y hy (by rwa [← rows a a' h])
  have of_cols (a a' : X) (h : ∀ u, L u a = L u a') : f a = f a' := by
    obtain ⟨y, hy⟩ := entry a a
    exact Subtype.ext (funext (hright a a a' y hy (by rwa [← h a])))
  choose rep hrep using (show ∀ q, ∃ a, f a = q from hsurj)
  have out (a : X) (y : Y) : ∃ b, 0 < L a b y :=
    positive_entry (t := fun b => L a b y) hπ (hsrc a y)
  choose target htarget using out
  let p (y : Y) (q : Q) := f (target (rep q) y)
  have support (a b : X) (y : Y) : 0 < L a b y ↔ p y (f a) = f b := by
    have hc : 0 < L a (target (rep (f a)) y) y := by
      have ht := htarget (rep (f a)) y
      rwa [rows _ _ (hrep (f a))] at ht
    constructor
    · intro hb
      exact Subtype.ext (funext (hright a _ b y hc hb))
    · intro he
      rwa [← cols _ _ he a]
  have bij (y : Y) : Function.Bijective (p y) := by
    constructor
    · intro u v huv
      obtain ⟨a, rfl⟩ := hsurj u
      obtain ⟨a', rfl⟩ := hsurj v
      obtain ⟨b, hb⟩ := hsurj (p y (f a'))
      exact of_cols _ _ (hleft a a' b y ((support _ _ _).mpr (huv.trans hb.symm))
        ((support _ _ _).mpr hb.symm))
    · intro v
      obtain ⟨b, rfl⟩ := hsurj v
      obtain ⟨a, ha⟩ := positive_entry (t := fun a => L a b y) hπ (htgt b y)
      exact ⟨f a, (support a b y).mp ha⟩
  let perm (y : Y) : Perm Q := Equiv.ofBijective (p y) (bij y)
  have masses := class_masses π L hL hsrc htgt f perm support rows cols
  let : DecidableEq Q := fun _ _ => Classical.propDecidable _
  let m (q : Q) : ℝ := ∑ x, if f x = q then π x else 0
  have constant (u v : Q) : m u = m v := by
    obtain ⟨a, rfl⟩ := hsurj u
    obtain ⟨b, rfl⟩ := hsurj v
    obtain ⟨y, hy⟩ := entry a b
    obtain ⟨ha, hb⟩ := masses a b y hy
    exact mul_right_cancel₀ hy.ne' (ha.trans hb.symm)
  have total (q : Q) : (Fintype.card Q : ℝ) * m q = 1 := by
    calc
      _ = ∑ _ : Q, m q := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ = ∑ u, m u := sum_congr rfl fun u _ => constant q u
      _ = 1 := by unfold m; rw [sum_comm]; simpa using hπsum
  refine ⟨Q, inferInstance, inferInstance, f, perm, hsurj, support, ?_, ?_, ?_⟩
  · intro a b y hy
    have hm : m (f a) * L a b y = 1 := (masses a b y hy).1
    have hn : m (f a) ≠ 0 := left_ne_zero_of_mul_eq_one hm
    exact mul_left_cancel₀ hn (hm.trans ((mul_comm _ _).trans (total (f a))).symm)
  · intro z
    exact eq_inv_of_mul_eq_one_right (total z)
  · intro u v
    obtain ⟨a, rfl⟩ := hsurj u
    obtain ⟨b, rfl⟩ := hsurj v
    obtain ⟨y, hy⟩ := entry a b
    exact ⟨y, (support a b y).mp hy⟩

open Classical in
/-- Equation (1), including uniform pushforward and disjoint probabilistic refinements. -/
def DifferenceModel [Fintype Y] (π : X → ℝ) (W : X → X → Y → ℝ) : Prop :=
  ∃ (H : Type) (_ : Group H) (_ : Fintype H) (f : X → H) (ν : H → Y → ℝ),
    (∀ g, ∑ x, (if f x = g then π x else 0) = (Fintype.card H : ℝ)⁻¹) ∧
    (∀ g y, 0 ≤ ν g y) ∧ (∀ g, ∑ y, ν g y = 1) ∧
    (∀ g h y, 0 < ν g y → 0 < ν h y → g = h) ∧
    ∀ x z y, W x z y = ν (f z * (f x)⁻¹) y

variable [Fintype Y]

open Classical in
/-- In regular coordinates a letter names a single difference `d y`.
Its conditional probability there is `μ y * |Q|`. -/
theorem difference_of_regular {Q : Type} [Fintype Q] (π : X → ℝ) (μ : Y → ℝ)
    (L : X → X → Y → ℝ) (hμ : ∀ y, 0 < μ y) (hL : ∀ a b y, 0 ≤ L a b y)
    (hrow : ∀ a b, ∑ y, μ y * L a b y = 1) (f : X → Q) (perm : Y → Perm Q)
    (hsurj : Function.Surjective f)
    (hsupp : ∀ a b y, 0 < L a b y ↔ perm y (f a) = f b)
    (hscale : ∀ a b y, 0 < L a b y → L a b y = Fintype.card Q)
    (hunif : ∀ z, ∑ a, (if f a = z then π a else 0) = (Fintype.card Q : ℝ)⁻¹)
    (hreg : Regular (Set.range perm)) : DifferenceModel π (fun x z y => μ y * L x z y) := by
  obtain ⟨H, e, he⟩ := hreg
  let : Fintype H := Fintype.ofEquiv Q e
  have translations (y : Y) : ∃ d : H, ∀ q, e (perm y q) = d * e q :=
    (he (perm y)).mp (Set.mem_range_self y)
  choose d hd using translations
  let ν (g : H) (y : Y) : ℝ := if d y = g then μ y * Fintype.card Q else 0
  have factor (a b : X) (y : Y) : μ y * L a b y = ν (e (f b) * (e (f a))⁻¹) y := by
    have test : d y = e (f b) * (e (f a))⁻¹ ↔ 0 < L a b y := by
      rw [eq_mul_inv_iff_mul_eq, ← hd, e.injective.eq_iff, hsupp]
    unfold ν
    split
    · next hy => rw [hscale a b y (test.mp hy)]
    · next hy => rw [le_antisymm (le_of_not_gt (mt test.mpr hy)) (hL a b y), mul_zero]
  refine ⟨H, inferInstance, inferInstance, fun x => e (f x), ν, ?_, ?_, ?_, ?_, factor⟩
  · intro g
    rw [← Fintype.card_congr e, ← hunif (e.symm g)]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : e (f x) = g
    · rw [ite_eq_left h, ite_eq_left (e.eq_symm_apply.mpr h)]
    · rw [ite_eq_right h, ite_eq_right (mt e.eq_symm_apply.mp h)]
  · intro g y
    unfold ν
    split
    · exact mul_nonneg (hμ y).le (Nat.cast_nonneg _)
    · exact le_rfl
  · intro g
    obtain ⟨a, ha⟩ := e.surjective.comp hsurj 1
    obtain ⟨b, hb⟩ := e.surjective.comp hsurj g
    change e (f a) = 1 at ha
    change e (f b) = g at hb
    have h := hrow a b
    simpa only [factor, ha, hb, inv_one, mul_one] using h
  · have name_eq (g : H) (y : Y) (hp : 0 < ν g y) : d y = g := by
      by_contra hn
      simp [ν, hn] at hp
    exact fun g h y hg hh => (name_eq g y hg).symm.trans (name_eq h y hh)

open Classical in
/-- Conversely, balance and disjoint refinements force the likelihood ratio
on the support to be the group order. Only balance at the source is needed. -/
theorem DifferenceModel.scale (π : X → ℝ) (μ : Y → ℝ) (L : X → X → Y → ℝ)
    (hμ : ∀ y, 0 < μ y) (hsrc : ∀ a y, ∑ b, π b * L a b y = 1)
    (hm : DifferenceModel π (fun x z y => μ y * L x z y)) :
    ∃ (H : Type) (_ : Group H) (_ : Fintype H) (f : X → H) (ν : H → Y → ℝ),
      (∀ g, ∑ x, (if f x = g then π x else 0) = (Fintype.card H : ℝ)⁻¹) ∧
      (∀ g y, 0 ≤ ν g y) ∧ (∀ g, ∑ y, ν g y = 1) ∧
      (∀ g h y, 0 < ν g y → 0 < ν h y → g = h) ∧
      (∀ x z y, μ y * L x z y = ν (f z * (f x)⁻¹) y) ∧
      ∀ a b y, 0 < L a b y → L a b y = Fintype.card H := by
  obtain ⟨H, hH, hfin, f, ν, hu, hn, hs, hd, he⟩ := hm
  change ∀ x z y, μ y * L x z y = ν (f z * (f x)⁻¹) y at he
  refine ⟨H, hH, hfin, f, ν, hu, hn, hs, hd, he, ?_⟩
  intro a b y hy
  have hb : 0 < ν (f b * (f a)⁻¹) y := by rw [← he]; exact mul_pos (hμ y) hy
  have hmass : (Fintype.card H : ℝ)⁻¹ * L a b y = 1 := by
    rw [← hu (f b), sum_mul, ← hsrc a y]
    refine sum_congr rfl fun x _ => ?_
    split
    · next hx =>
        have hx' : L a x y = L a b y := by
          apply mul_left_cancel₀ (hμ y).ne'
          rw [he, he, hx]
        rw [hx']
    · next hx =>
        have hv : ν (f x * (f a)⁻¹) y = 0 := by
          refine le_antisymm (le_of_not_gt fun hp => ?_) (hn _ _)
          exact hx (mul_right_cancel (hd _ _ y hp hb))
        have hx' : L a x y = 0 := by
          apply mul_left_cancel₀ (hμ y).ne'
          rw [he, hv, mul_zero]
        rw [hx', mul_zero, zero_mul]
  exact eq_of_inv_mul_eq_one hmass |>.symm

end MemoryProbe
