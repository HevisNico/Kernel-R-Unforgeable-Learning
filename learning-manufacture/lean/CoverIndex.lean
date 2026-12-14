module

public import CoverGirth
public import Mathlib.Logic.Equiv.Fin.Basic

/-! A direct row algorithm at every length n ≥ 5. The frame uses four
base-2^s digits. Spare variables are unused and the last batch of rows
may be partial. -/
@[expose] public section
namespace GrowingDegree.Cover
open TriSum

def bits (n : ℕ) := Nat.log 2 (n/5) / 4
def volume (s : ℕ) := (2^s * 2^s)*(2^s * 2^s)

theorem volume_eq (s : ℕ) : volume s = 2^(4*s) := by
  unfold volume
  rw [← pow_add,← pow_add]
  congr 1; omega

variable {n s : ℕ}

theorem capacity (hn : 5 ≤ n) : 5*volume (bits n) ≤ n ∧ 2*n ≤ 160*volume (bits n) := by
  have a : 2^(4*bits n) ≤ n/5 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by unfold bits; omega :
      4*bits n ≤ Nat.log 2 (n/5))).trans (Nat.pow_log_le_self _ (by omega))
  have b : n/5 < 2^(4*bits n+4) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n/5)).trans_le
      (Nat.pow_le_pow_right (by decide) (by unfold bits; omega))
  rw [pow_add] at b
  rw [volume_eq]
  omega

def indexFrame (s : ℕ) : Frame s ≃ Fin (volume s) :=
  (Equiv.prodCongr finProdFinEquiv finProdFinEquiv).trans finProdFinEquiv

def index (s d : ℕ) : Fin d × Frame s ≃ Fin (d*volume s) :=
  (Equiv.prodCongr (Equiv.refl _) (indexFrame s)).trans finProdFinEquiv

def unpack (hn : 5 ≤ n) (k : Fin (2*n)) :=
  (index (bits n) 160).symm (Fin.castLE (capacity hn).2 k)

def address (hn : 5 ≤ n) (p : Fin 5 × Frame (bits n)) :=
  Fin.castLE (capacity hn).1 (index (bits n) 5 p)

def readBack (n : ℕ) (v : Fin n) : Fin 5 × Frame (bits n) :=
  (index (bits n) 5).symm ⟨v.val % (5*volume (bits n)),Nat.mod_lt _ (by unfold volume; positivity)⟩

theorem read_address (hn : 5 ≤ n) (p : Fin 5 × Frame (bits n)) :
    readBack n (address hn p) = p := by
  unfold readBack address
  have eq : (⟨(Fin.castLE (capacity hn).1 (index (bits n) 5 p)).val % (5*volume (bits n)),
      Nat.mod_lt _ (by unfold volume; positivity)⟩ : Fin (5*volume (bits n))) =
      index (bits n) 5 p := Fin.ext (Nat.mod_eq_of_lt (index (bits n) 5 p).isLt)
  rw [eq,Equiv.symm_apply_apply]

def entry (hn : 5 ≤ n) (k : Fin (2*n)) (a : Fin 5) : Fin n :=
  let z := unpack hn k
  address hn (a,shift (z.1,a) z.2)

def host (n : ℕ) (hn : 5 ≤ n) : Host n (2*n) := fun k =>
  ⟨entry hn k,by
    intro a b eq
    have e := congrArg (readBack n) eq
    simp only [entry,read_address] at e
    exact (Prod.mk.inj e).1⟩

def chart (hn : 5 ≤ n) : Chart (host n hn) (bits n) where
  row := unpack hn
  vertex := readBack n
  inj := by
    intro k l e
    have g := (index (bits n) 160).symm.injective e
    have hv := congrArg Fin.val g
    exact Fin.ext hv
  rule := fun k a => read_address hn (a,shift ((unpack hn k).1,a) (unpack hn k).2)

theorem enough_bits (n : ℕ) (h : 10000 ≤ height n) :
    25*(2*((height n+1+(height n+1)+1)+1)+1+1) < bits n := by
  have hl : 3 ≤ Nat.log 2 n := by unfold height at h; omega
  have e : 2^(Nat.log 2 n-3)*2^3 ≤ n := by
    rw [← pow_add,Nat.sub_add_cancel hl]
    exact Nat.pow_log_le_self _ (by
      intro g; subst n; simp at hl)
  have f := Nat.le_log_of_pow_le (by decide : 1 < 2)
    (show 2^(Nat.log 2 n-3) ≤ n/5 by omega)
  unfold height bits at *
  omega

end GrowingDegree.Cover
