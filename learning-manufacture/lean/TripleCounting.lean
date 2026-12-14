module

public import TripleSwap
public import TriSumCount

/-! Count switchings by recording the two slots in the new matching.
The inverse map requires no information about how the first slot was chosen. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.Triple.Config
open scoped Classical BigOperators
open TriSum
variable {n m : ℕ}

theorem count_switch (P Q : Config n m → Prop) (s : Config n m → Slot m)
    (avoid : Config n m → Finset (Slot m))
    (code : Config n m → Finset (Slot m × Slot m)) (b : ℕ)
    (free : ∀ c, P c → (avoid c).card + n ≤ m*3)
    (size : ∀ c, (code c).card ≤ b)
    (ok : ∀ c, P c → ∀ t ∉ avoid c, ∃ h : c.Apart (s c) t,
      Q (flip h) ∧ (s c,t) ∈ code (flip h)) :
    Fintype.card {c // P c} * n ≤ Fintype.card {c // Q c} * b := by
  let X := {c // P c}
  let Y := {c // Q c}
  let T (c : X) := (avoid c.val)ᶜ
  have avail (c : X) : n ≤ (T c).card := by
    have e := free c.val c.property
    simp only [T,Finset.card_compl,Slot,Fintype.card_prod,Fintype.card_fin]
    omega
  let D := Σ c : X, ↥(T c)
  let E := Σ c : Y, ↥(code c.val)
  choose h good using fun x : D => ok x.1.val x.1.property x.2.val
    (Finset.mem_compl.mp x.2.property)
  let f (x : D) : E :=
    ⟨⟨flip (h x),(good x).1⟩,⟨(s x.1.val,x.2.val),(good x).2⟩⟩
  have injf : Function.Injective f := by
    rintro ⟨c,t⟩ ⟨d,u⟩ eq
    have out := congrArg (fun y : E => y.1.val.e) eq
    have slotsEq : (s c.val,t.val) = (s d.val,u.val) :=
      congrArg (fun y : E => y.2.val) eq
    have orig : c.val.e = d.val.e := by
      rw [← restore (h ⟨c,t⟩),← restore (h ⟨d,u⟩)]
      exact congrArg₂ Equiv.trans (congrArg₂ Equiv.swap
        (Prod.mk.inj slotsEq).1 (Prod.mk.inj slotsEq).2) out
    have eqc : c = d := Subtype.ext (inj orig)
    subst d
    rw [show t = u from Subtype.ext (Prod.mk.inj slotsEq).2]
  refine le_trans ?_ ((Fintype.card_le_of_injective f injf).trans ?_)
  · simp only [D,Fintype.card_sigma,Fintype.card_coe]
    simpa [X] using Finset.sum_le_sum (s := Finset.univ) (fun c _ => avail c)
  · simp only [E,Fintype.card_sigma,Fintype.card_coe]
    simpa [Y] using Finset.sum_le_sum (s := Finset.univ) (fun c : Y => fun _ => size c.val)

theorem expect_ratio {P Q : Config n m → Prop} {b : ℕ} (hn : 0 < n)
    (cnt : Fintype.card {c // P c} * n ≤ Fintype.card {c // Q c} * b) :
    (𝔼 c, flag (P c)) ≤ (𝔼 c, flag (Q c)) * (b / (n:ℝ)) := by
  rw [flag_prob,flag_prob,div_mul_eq_mul_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (le_div_iff₀ (by positivity : 0 < (n:ℝ))).mpr (by exact_mod_cast cnt)

def Inside (I : Finset (Slot m)) (S : Finset (Fin n)) (c : Config n m) :=
  ∀ s ∈ I, c.H s.1 s.2 ∈ S

theorem single (I : Finset (Slot m)) (S : Finset (Fin n)) (s : Slot m) (hs : s ∉ I)
    (room : 432 + I.card + n ≤ m*3) (hn : 0 < n) :
    (𝔼 c, flag (Inside (insert s I) S c)) ≤
      (𝔼 c, flag (Inside I S c)) * ((↑(S.card*4) : ℝ) / n) := by
  apply expect_ratio hn
  refine count_switch _ _ (fun _ => s) (fun c => c.zone s.1 1 ∪ I)
    (fun c => {s} ×ˢ c.slots S) _ ?_ ?_ ?_
  · intro c _
    have h := c.zone_size s.1 1
    have e := Finset.card_union_le (c.zone s.1 1) I
    omega
  · intro c
    simp [size]
  intro c hc t ht
  have g := not_or.mp (mt Finset.mem_union.mpr ht)
  have h := c.apart g.1
  refine ⟨h,?_,Finset.mem_product.mpr ⟨by simp,((flip h).mem_slots).mpr ?_⟩⟩
  · intro u hu
    change (c.e (Equiv.swap s t u)).1 ∈ S
    rw [Equiv.swap_apply_of_ne_of_ne (show u ≠ s from fun e => hs (e ▸ hu))
      (show u ≠ t from fun e => g.2 (e ▸ hu)),c.realizes]
    exact hc u (Finset.mem_insert_of_mem hu)
  · change c.val s t t.1 t.2 ∈ S
    rw [c.rev,c.moved]
    exact hc s (Finset.mem_insert_self _ _)

theorem containment (I : Finset (Slot m)) (S : Finset (Fin n))
    (room : 432 + I.card + n ≤ m*3) (hn : 0 < n) :
    (𝔼 c, flag (Inside I S c)) ≤ ((↑(S.card*4) : ℝ) / n)^I.card := by
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty,pow_zero]
    rw [flag_prob]
    exact div_le_one_of_le₀ (by exact_mod_cast Fintype.card_subtype_le _) (by positivity)
  | @insert s I hs ih =>
    rw [Finset.card_insert_of_notMem hs] at room ⊢
    rw [pow_succ]
    exact (single I S s hs (by omega) hn).trans
      (mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity))

end GrowingDegree.Triple.Config
