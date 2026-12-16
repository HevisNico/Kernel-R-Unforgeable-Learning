module

public import AndreevTowerPairs

/-! # Divisor pairs in a reduced residue class

Every divisor of an integer in a unit class has a unique unit class.
This lets finite harmonic sums of convolutions be regrouped by the
first factor and its residue class.
-/

@[expose] public section
namespace Andreev.Tower
open Finset

variable {k X : ℕ}

def progression (X : ℕ) (a : GroupAt k) :=
  (Icc 1 X).filter fun n : ℕ => (n : ZMod (step k)) = a.val

theorem mem_progression {a : GroupAt k} {n : ℕ} : n ∈ progression X a ↔
    (0 < n ∧ n ≤ X) ∧ (n : ZMod (step k)) = a.val := by
  rw [progression, mem_filter, mem_Icc]
  rfl

theorem prog_mul {a x : GroupAt k} {p r : ℕ} (hp : p ∈ progression X x)
    (hr : r ∈ progression (X/p) (a/x)) : p*r ∈ progression X a := by
  obtain ⟨⟨pos,_⟩,e⟩ := mem_progression.mp hp
  obtain ⟨⟨rp,lim⟩,f⟩ := mem_progression.mp hr
  refine mem_progression.mpr ⟨⟨Nat.mul_pos pos rp, ?_⟩, ?_⟩
  · rw [mul_comm]
    exact (Nat.le_div_iff_mul_le pos).mp lim
  · rw [Nat.cast_mul, e, f, ← Units.val_mul, mul_div_cancel]

theorem prog_split {a : GroupAt k} {p r : ℕ} (h : p*r ∈ progression X a) :
    ∃ x : GroupAt k, p ∈ progression X x ∧ r ∈ progression (X/p) (a/x) := by
  obtain ⟨⟨pos,lim⟩,eq⟩ := mem_progression.mp h
  have hp : 0 < p := Nat.pos_of_ne_zero (mul_ne_zero_iff.mp pos.ne').1
  have hr : 0 < r := Nat.pos_of_ne_zero (mul_ne_zero_iff.mp pos.ne').2
  rw [Nat.cast_mul] at eq
  have unit : IsUnit ((p : ZMod (step k)) * r) := eq.symm ▸ a.isUnit
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := IsUnit.mul_iff.mp unit
  have pair : x*y = a := Units.ext (by rw [Units.val_mul, hx, hy, eq])
  have e : y = a/x := by rw [← pair, mul_comm x y, mul_div_cancel_right]
  refine ⟨x, mem_progression.mpr
    ⟨⟨hp,(Nat.le_mul_of_pos_right p hr).trans lim⟩,hx.symm⟩,
    mem_progression.mpr ⟨⟨hr,(Nat.le_div_iff_mul_le hp).mpr ?_⟩, ?_⟩⟩
  · rwa [mul_comm]
  · rw [← e, hy]

theorem sum_pairs {M : Type} [AddCommMonoid M] (a : GroupAt k) (X : ℕ) (f : ℕ → ℕ → M) :
    ∑ x : GroupAt k, ∑ p ∈ progression X x, ∑ r ∈ progression (X/p) (a/x), f p r =
      ∑ n ∈ progression X a, ∑ z ∈ n.divisorsAntidiagonal, f z.1 z.2 := by
  simp_rw [sum_sigma' (σ := fun _ : ℕ => ℕ) (progression X _) _ f]
  rw [sum_sigma', sum_sigma']
  apply sum_bij (fun z _ => ⟨z.2.1 * z.2.2,(z.2.1,z.2.2)⟩)
  · rintro ⟨x,p,r⟩ h
    obtain ⟨hp,hr⟩ := mem_sigma.mp (mem_sigma.mp h).2
    have pr := prog_mul hp hr
    exact mem_sigma.mpr ⟨pr, Nat.mem_divisorsAntidiagonal.mpr
      ⟨rfl,(mem_progression.mp pr).1.1.ne'⟩⟩
  · rintro ⟨x,p,r⟩ h ⟨y,q,s⟩ g eq
    have same : (p,r) = (q,s) := congrArg (fun z : Σ _ : ℕ, ℕ × ℕ => z.2) eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    have hx := (mem_progression.mp (mem_sigma.mp (mem_sigma.mp h).2).1).2
    have hy := (mem_progression.mp (mem_sigma.mp (mem_sigma.mp g).2).1).2
    have e : x = y := Units.ext (hx.symm.trans hy)
    rw [e]
  · rintro ⟨n,p,r⟩ h
    obtain ⟨hn,hd⟩ := mem_sigma.mp h
    have e : p*r = n := (Nat.mem_divisorsAntidiagonal.mp hd).1
    subst n
    obtain ⟨x,hp,hr⟩ := prog_split hn
    exact ⟨⟨x,p,r⟩,mem_sigma.mpr ⟨mem_univ _,mem_sigma.mpr ⟨hp,hr⟩⟩,rfl⟩
  · intros; rfl

variable {K : Type} [Field K]

def coefficient (Y : ℕ) (f : ℕ → K) (m : ℕ) :=
  if m.Coprime Y.factorial then f m / m else 0

def harmonic (Y X : ℕ) (a : GroupAt k) (f : ℕ → K) :=
  ∑ n ∈ progression X a, coefficient Y f n

theorem harmonic_conv (Y X : ℕ) (a : GroupAt k) (f g : ℕ → K) :
    harmonic Y X a (fun n => ∑ z ∈ n.divisorsAntidiagonal, f z.1 * g z.2) =
      ∑ x : GroupAt k, ∑ p ∈ progression X x,
        coefficient Y f p * harmonic Y (X/p) (a/x) g := by
  unfold harmonic
  simp_rw [mul_sum]
  rw [sum_pairs a X (fun p r => coefficient Y f p * coefficient Y g r)]
  apply sum_congr rfl
  intro n _
  unfold coefficient
  dsimp only
  by_cases hn : n.Coprime Y.factorial
  · rw [ite_eq_left hn, div_eq_mul_inv, sum_mul]
    apply sum_congr rfl
    intro z hz
    have e := (Nat.mem_divisorsAntidiagonal.mp hz).1
    rw [← e] at hn ⊢
    obtain ⟨hl,hr⟩ := Nat.coprime_mul_iff_left.mp hn
    rw [ite_eq_left hl, ite_eq_left hr, Nat.cast_mul, div_mul_div_comm, div_eq_mul_inv]
  · rw [ite_eq_right hn]
    symm
    apply sum_eq_zero
    intro z hz
    have e := (Nat.mem_divisorsAntidiagonal.mp hz).1
    rw [← e, Nat.coprime_mul_iff_left] at hn
    by_cases h : z.1.Coprime Y.factorial
    · rw [ite_eq_right (show ¬z.2.Coprime Y.factorial from fun e => hn ⟨h,e⟩), mul_zero]
    · rw [ite_eq_right h, zero_mul]

end Andreev.Tower
