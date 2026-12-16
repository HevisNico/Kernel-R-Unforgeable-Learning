module

public import AndreevMachineInput

/-! # Decision and counting on binary strings

A clocked certificate machine receives two unmarked binary strings.
The length bound and the time bound are polynomials in the public length.
All lengths up to the bound are counted. A halted computation accepts
exactly when the first output bit is one.
-/

@[expose] public section
namespace Andreev.Machine
open BitProgram Families

structure Clock where
  k : ℕ
  d : ℕ

def Clock.atSize (c : Clock) (n : ℕ) := c.k * (n+1)^c.d

theorem Clock.poly (c : Clock) : Poly c.atSize := ⟨_,_,fun _ => le_rfl⟩

theorem Clock.fast (c : Clock) : Fast c.atSize :=
  (Fast.constNat c.k).mul ((Fast.add .id' (.constNat 1)).pow c.d)

structure Checker where
  machine : Program
  limit : Clock
  time : Clock

def Checker.Pass (V : Checker) (x w : Tape) : Prop :=
  let y := V.machine.run x w (V.time.atSize x.length)
  w.length ≤ V.limit.atSize x.length ∧ y.1 = none ∧ y.2.a.head? = some true

abbrev Checker.Cert (V : Checker) (x : Tape) := {w : Tape // V.Pass x w}

def InNP (L : Tape → Prop) : Prop := ∃ V : Checker, ∀ x, L x ↔ Nonempty (V.Cert x)

def InSharpP (f : Tape → ℕ) : Prop := ∃ V : Checker, ∀ x, f x = Nat.card (V.Cert x)

def Computes (f : Tape → Tape) : Prop :=
  ∃ (P : Program) (c : Clock), ∀ x, ∃ y : Store,
    P.Runs (start x []) y (c.atSize x.length) ∧ y.a = f x

def NPComplete (L : Tape → Prop) : Prop :=
  InNP L ∧ ∀ K, InNP K → ∃ f, Computes f ∧ ∀ x, K x ↔ L (f x)

def SharpPComplete (g : Tape → ℕ) : Prop :=
  InSharpP g ∧ ∀ h, InSharpP h → ∃ f, Computes f ∧ ∀ x, h x = g (f x)

theorem transducer {f : Gates.Message → Tape} (h : Fast f) :
    Computes (fun x => f (raw x)) := by
  obtain ⟨P,k,d,hP⟩ := simulate h
  obtain ⟨_,q,_,hq,bd⟩ := h
  have sz := (Poly.linear.scale 3).add (.const 2)
  have cost := (((Poly.linear.scale 7).add (.const 5)).add
    (((sz.add (.const 1)).pow d).scale k)).add
      (((poly_comp hq sz).scale 5).add (.const 3))
  obtain ⟨b,e,le⟩ := cost
  refine ⟨((loadInput true).seq P).seq (strip.seq rewind),⟨b,e⟩,fun x =>
    ⟨frame (f (raw x)) [] [],?_,rfl⟩⟩
  have input := load_public x []
  have mid := hP (raw x) _ (rawBits x).le [] [] []
  simp only [List.append_nil] at input mid
  have out := (bd (raw x) _ (rawBits x).le).2
  rw [tapeBits] at out
  exact ((input.seq mid).seq (unpack_runs _)).mono ((show _ ≤ _ from by
    apply Nat.add_le_add_left
    omega).trans (le x.length))

theorem checker {f : Gates.Message × Gates.Message → Bool} (h : Fast f) (c : Clock) :
    ∃ V : Checker, ∀ x w, V.Pass x w ↔
      w.length ≤ c.atSize x.length ∧ f (raw x,raw w) = true := by
  obtain ⟨P,k,d,hP⟩ := simulate h
  have sz := ((Poly.linear.scale 3).add (.const 2)).add ((c.poly.scale 3).add (.const 2))
  have cost := (((c.poly.scale 7).add (Poly.linear.scale 7)).add (.const 10)).add
    (((sz.add (.const 1)).pow d).scale k)
  obtain ⟨b,e,le⟩ := cost
  let R := ((loadInput false).seq (loadInput true)).seq P
  refine ⟨⟨R,c,⟨b,e⟩⟩,fun x w => ?_⟩
  unfold Checker.Pass
  dsimp only [Clock.atSize]
  apply and_congr_right
  intro hw
  change w.length ≤ c.atSize x.length at hw
  have size : bits (raw x,raw w) ≤ 3*x.length+2 + (3*c.atSize x.length+2) := by
    rw [pair_bits,rawBits,rawBits]
    omega
  have mid := hP _ _ size [] [] []
  rw [List.append_nil,List.append_nil,wire_bool] at mid
  have run := ((load_both x w).seq mid).result
    ((Nat.add_le_add (show 7*w.length+7*x.length+10 ≤
      7*c.atSize x.length+7*x.length+10 from by omega) le_rfl).trans (le x.length))
  unfold R
  rw [run]
  simp [frame,bank]

end Andreev.Machine
