module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.FinCases

/-! A three-cycle version of the word construction in §6. All three-cycles
are conjugate inside A₅, and a commutator of two of them is a three-cycle. -/
@[expose] public section
namespace GrowingDegree.Words
open Equiv Equiv.Perm

abbrev A := alternatingGroup (Fin 5)
def Three (g : A) := IsThreeCycle (g : Perm (Fin 5))

def cycle (i j k : Fin 5) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : A :=
  ⟨swap i k * swap i j, (isThreeCycle_swap_mul_swap_same ik ij jk.symm).mem_alternatingGroup⟩

theorem three_cycle {i j k : Fin 5} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    Three (cycle i j k ij ik jk) :=
  isThreeCycle_swap_mul_swap_same ik ij jk.symm

def comm (u v : A) := u*v*u⁻¹*v⁻¹

theorem split_three (g : A) (hg : Three g) :
    ∃ u v, Three u ∧ Three v ∧ comm u v = g := by
  let a := cycle 0 1 2 (by decide) (by decide) (by decide)
  let b := cycle 0 3 4 (by decide) (by decide) (by decide)
  let c := cycle 0 1 3 (by decide) (by decide) (by decide)
  have hc : comm a b = c := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl
  obtain ⟨w, hw⟩ := isConj_iff.mp
    (alternatingGroup.isThreeCycle_isConj (by simp : 5 ≤ Nat.card (Fin 5))
      (σ := c) (τ := g) (three_cycle _ _ _) hg)
  have conj : ∀ x : A, Three x → Three (w*x*w⁻¹) := by
    intro x hx
    unfold Three IsThreeCycle at *
    exact (isConj_iff_cycleType_eq.mp (isConj_iff.mpr ⟨(w : Perm (Fin 5)), rfl⟩)).symm.trans hx
  refine ⟨w*a*w⁻¹,w*b*w⁻¹,conj a (three_cycle _ _ _),conj b (three_cycle _ _ _),?_⟩
  rw [← hw, ← hc]
  unfold comm
  group

def reach (n : ℕ) (g : A) : Prop :=
  ∃ l : List A, l.length ≤ n ∧ (∀ x ∈ l, Three x) ∧ l.prod = g

private theorem extend (n : ℕ) (g x : A) (hg : reach n g) (hx : Three x) :
    reach (n+1) (x*g) := by
  obtain ⟨l,h,b,rfl⟩ := hg
  refine ⟨x::l, Nat.succ_le_succ h, ?_, List.prod_cons⟩
  intro y hy
  rcases List.mem_cons.mp hy with rfl | m
  · exact hx
  · exact b y m

private theorem saturated (n : ℕ) (h : ∀ g, reach (n+1) g → reach n g) :
    ∀ g, reach n g := by
  let H : Subgroup A := {
    carrier := {x | ∀ y, reach n y ↔ reach n (x*y)}
    one_mem' := by intro y; simp
    mul_mem' := by
      intro a b ha hb y
      rw [mul_assoc]
      exact (hb y).trans (ha (b*y))
    inv_mem' := by
      intro x hx y
      simpa using (hx (x⁻¹*y)).symm }
  have top : ⊤ ≤ H := by
    rw [← alternatingGroup.closure_isThreeCycles_eq_top, Subgroup.closure_le]
    intro x hx y
    constructor
    · exact fun hy => h _ (extend n y x hy hx)
    · intro hy
      have hi : Three x⁻¹ := IsThreeCycle.inv hx
      simpa using h _ (extend n (x*y) x⁻¹ hy hi)
  intro g
  have t : g ∈ H := top (Subgroup.mem_top g)
  simpa using (t 1).mp ⟨[], Nat.zero_le _, by simp, rfl⟩

theorem diameter (g : A) : reach 59 g := by
  classical
  let R := fun n => Finset.univ.filter (reach n)
  have mem : ∀ n x, x ∈ R n ↔ reach n x := by simp [R]
  have growth : ∀ n, (∀ x, reach n x) ∨ n+1 ≤ (R n).card := by
    intro n
    induction n with
    | zero =>
      right
      exact Finset.card_pos.mpr ⟨1,(mem 0 1).mpr ⟨[],le_rfl,by simp,rfl⟩⟩
    | succ n ih =>
      have inc : R n ⊆ R (n+1) := by
        intro x hx
        obtain ⟨l,hl,b,e⟩ := (mem n x).mp hx
        exact (mem _ _).mpr ⟨l,hl.trans (Nat.le_succ _),b,e⟩
      by_cases sub : R (n+1) ⊆ R n
      · have hall := saturated n fun x hx => (mem n x).mp (sub ((mem _ _).mpr hx))
        exact .inl fun x => (mem _ _).mp (inc ((mem n x).mpr (hall x)))
      rcases ih with ok | bound
      · exact .inl fun x => (mem _ _).mp (inc ((mem n x).mpr (ok x)))
      · exact .inr (Nat.succ_le_of_lt (bound.trans_lt (Finset.card_lt_card ⟨inc,sub⟩)))
  rcases growth 59 with ok | bound
  · exact ok g
  have card : Fintype.card A = 60 := by
    unfold A
    rw [card_alternatingGroup, Fintype.card_fin]
    decide
  have eq : R 59 = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    (by rw [Finset.card_univ, card]; exact bound)
  exact (mem _ _).mp (by rw [eq]; exact Finset.mem_univ _)


variable {X I : Type*} (v : I → X → Bool)

/-- Binary AND depth. Negation costs no additional depth. -/
inductive Formula : ℕ → (X → Bool) → Prop
  | input (i : I) : Formula 0 (v i)
  | const (b : Bool) : Formula 0 (fun _ => b)
  | neg {d f} : Formula d f → Formula d (fun x => !(f x))
  | both {d f g} : Formula d f → Formula d g → Formula (d+1) (fun x => f x && g x)
  | pad {d f} : Formula d f → Formula (d+1) f

def Single (w : X → A) : Prop :=
  (∃ a, ∀ x, w x = a) ∨ ∃ i, ∃ h : Bool → A, ∀ x, w x = h (v i x)

abbrev Letter := {w : X → A // Single v w}
abbrev Word := List (Letter v)
variable {v}

def run (w : Word v) (x : X) := (w.map (fun a => a.val x)).prod

theorem append (u w : Word v) (x : X) :
    run (u ++ w) x = run u x * run w x := by simp [run]

def transform (h : A → A) (a : Letter v) : Letter v :=
  ⟨fun x => h (a.val x), by
    rcases a.property with ⟨b,hb⟩ | ⟨i,g,hg⟩
    · exact .inl ⟨h b,fun x => congrArg h (hb x)⟩
    · exact .inr ⟨i,h ∘ g,fun x => congrArg h (hg x)⟩⟩

def reverseInv (w : Word v) : Word v := w.reverse.map (transform Inv.inv)

@[simp] theorem reverse_length (w : Word v) : (reverseInv w).length = w.length := by
  simp [reverseInv]

theorem reverse_run (w : Word v) (x : X) : run (reverseInv w) x = (run w x)⁻¹ := by
  induction w with
  | nil => simp [run,reverseInv]
  | cons a w ih =>
    rw [show reverseInv (a::w) = reverseInv w ++ [transform Inv.inv a] by simp [reverseInv],
      append, ih]
    simp [run,transform]

def shift (a : A) (w : Word v) : Word v :=
  w.modifyHead (transform (a * ·))

@[simp] theorem shift_length (a : A) (w : Word v) : (shift a w).length = w.length := by
  cases w <;> rfl

theorem shift_run (a : A) (w : Word v) (hw : 0 < w.length) (x : X) :
    run (shift a w) x = a * run w x := by
  cases w with
  | nil => contradiction
  | cons c w => simp [run,shift,transform,mul_assoc]

theorem compile {d f} (F : Formula v d f) (g : A) (hg : Three g) :
    ∃ w : Word v, 0 < w.length ∧ w.length ≤ 4^d ∧
      ∀ x, run w x = if f x then g else 1 := by
  induction F generalizing g with
  | input i =>
    let h := fun b : Bool => if b then g else (1:A)
    exact ⟨[⟨fun x => h (v i x),.inr ⟨i,h,fun _ => rfl⟩⟩],by simp,by simp,
      fun x => by simp [run,h]⟩
  | const b =>
    let a := if b then g else (1:A)
    exact ⟨[⟨fun _ => a,.inl ⟨a,fun _ => rfl⟩⟩],by simp,by simp,
      fun x => by simp [run,a]⟩
  | @neg d f _ ih =>
    obtain ⟨w,p,l,h⟩ := ih g hg
    refine ⟨shift g (reverseInv w),by simpa,by simpa,fun x => ?_⟩
    rw [shift_run _ _ (by simpa),reverse_run,h]
    by_cases hf : f x = true <;> simp [hf]
  | @both d f k _ _ ih ik =>
    obtain ⟨a,b,ha,hb,rfl⟩ := split_three g hg
    obtain ⟨u,pu,lu,hu⟩ := ih a ha
    obtain ⟨w,pw,lw,hw⟩ := ik b hb
    refine ⟨u ++ w ++ reverseInv u ++ reverseInv w, ?_, ?_, fun x => ?_⟩
    · simp only [List.length_append,reverse_length]; omega
    · simp only [List.length_append,reverse_length,pow_succ]; omega
    · simp only [append, reverse_run, hu, hw]
      by_cases hf : f x = true <;> by_cases hk : k x = true <;> simp [hf,hk,comm]
  | pad _ ih =>
    obtain ⟨w,p,l,h⟩ := ih g hg
    exact ⟨w,p,l.trans (by rw [pow_succ]; omega),h⟩

theorem selector {d f} (F : Formula v d f) (a b : A) :
    ∃ w : Word v, 0 < w.length ∧ w.length ≤ 59 * 4^d ∧
      ∀ x, run w x = if f x then b else a := by
  have join : ∀ l : List A, (∀ g ∈ l, Three g) →
      ∃ w : Word v, l.length ≤ w.length ∧ w.length ≤ l.length * 4^d ∧
        ∀ x, run w x = if f x then l.prod else 1 := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨[],le_rfl,by simp,by simp [run]⟩
    | cons g l ih =>
      intro h
      obtain ⟨u,p,m,hu⟩ := compile F g (h g (by simp))
      obtain ⟨w,q,n,hw⟩ := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
      refine ⟨u ++ w, ?_, ?_, fun x => ?_⟩
      · rw [List.length_append, List.length_cons]; omega
      · rw [List.length_append, List.length_cons, Nat.add_mul, one_mul]; omega
      · rw [append, hu, hw]
        cases f x <;> simp
  obtain ⟨l,hl,t,e⟩ := diameter (a⁻¹*b)
  by_cases z : l = []
  · subst l
    have ab : a = b := by
      have h := congrArg (a * ·) e
      simpa using h
    subst b
    exact ⟨[⟨fun _ => a,.inl ⟨a,fun _ => rfl⟩⟩],by simp,
      by simp only [List.length_singleton]; have : 0 < 4^d := Nat.pow_pos (by decide); omega,
      by simp [run]⟩
  obtain ⟨w,p,m,hw⟩ := join l t
  have pos := (List.length_pos_iff.mpr z).trans_le p
  refine ⟨shift a w,by simpa,by rw [shift_length]; exact m.trans (Nat.mul_le_mul_right _ hl),?_⟩
  intro x
  rw [shift_run _ _ pos,hw,e]
  cases f x <;> simp

end GrowingDegree.Words
