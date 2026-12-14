module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.GCD
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! Integral involutions for a finite cover. A reduced walk can be
recognised by the cone of its last edge. -/
@[expose] public section
namespace GrowingDegree.Cover

abbrev Point := ℤ × ℤ
abbrev Label := Fin 160 × Fin 5

def center (i : Label) : ℤ := 4 * (5*(i.1.val:ℤ)+i.2.val)
def delta (i : Label) (p : Point) := p.1 - center i * p.2
def move (i : Label) (p : Point) : Point :=
  let y := 2*delta i p - p.2
  (delta i p + center i*y,y)

theorem twice (i : Label) (p : Point) : move i (move i p) = p := by
  ext <;> simp only [move,delta] <;> ring

def Cone (i : Label) (p : Point) := 0 < |p.2| ∧ |delta i p| ≤ |p.2|
def Small (b : ℤ) (p : Point) := |p.1| ≤ b ∧ |p.2| ≤ b
def start : Point := (1,0)

theorem gap {i j : Label} (h : i ≠ j) : 4 ≤ |center i - center j| := by
  unfold center
  have ne : i.1 ≠ j.1 ∨ i.2 ≠ j.2 := by
    by_contra! e
    exact h (Prod.ext e.1 e.2)
  rw [le_abs]; omega

theorem far {i j : Label} (h : i ≠ j) {p : Point} (g : Cone j p) :
    0 < |delta i p| ∧ |p.2| ≤ |delta i p| := by
  have h1 := mul_le_mul_of_nonneg_right (gap h) (abs_nonneg p.2)
  rw [← abs_mul,show (center i-center j)*p.2 = delta j p - delta i p by unfold delta; ring] at h1
  have h2 := abs_sub (delta j p) (delta i p)
  constructor <;> linarith [g.1,g.2]

theorem unique {i j : Label} {p : Point} (a : Cone i p) (b : Cone j p) : i = j := by
  by_contra h
  have h1 := mul_le_mul_of_nonneg_right (gap h) (abs_nonneg p.2)
  rw [← abs_mul,show (center i-center j)*p.2 = delta j p - delta i p by unfold delta; ring] at h1
  linarith [abs_sub (delta j p) (delta i p),a.1,a.2,b.2]

theorem enter (i : Label) (p : Point) (h : p = start ∨ ∃ j, i ≠ j ∧ Cone j p) :
    Cone i (move i p) := by
  have b : 0 < |delta i p| ∧ |p.2| ≤ |delta i p| := by
    rcases h with rfl|⟨j,ne,h⟩
    · simp [delta,start]
    exact far ne h
  have e : delta i (move i p) = delta i p := by simp [delta,move]
  rw [Cone,e]
  change 0 < |2*delta i p - p.2| ∧ |delta i p| ≤ |2*delta i p - p.2|
  simp only [abs_eq_max_neg] at b ⊢
  omega

theorem size {b : ℤ} (i : Label) {p : Point} (h : Small b p) :
    Small (2^25*b) (move i p) := by
  have g : |center i| ≤ 3200 := by unfold center; rw [abs_le]; omega
  have n : 0 ≤ b := (abs_nonneg _).trans h.1
  have d : |delta i p| ≤ 3201*b := by
    have u := mul_le_mul g h.2 (abs_nonneg _) (by decide)
    rw [← abs_mul] at u
    exact (abs_sub _ _).trans (by linarith [h.1])
  have y : |(move i p).2| ≤ 6403*b := by
    change |2*delta i p - p.2| ≤ _
    have := h.2
    simp only [abs_eq_max_neg] at d this ⊢
    omega
  have u := mul_le_mul g y (abs_nonneg _) (by decide)
  rw [← abs_mul] at u
  constructor
  · change |delta i p + center i * (move i p).2| ≤ _
    exact (abs_add_le _ _).trans (by linarith)
  linarith

def Same (M : ℤ) (p q : Point) := p.1 ≡ q.1 [ZMOD M] ∧ p.2 ≡ q.2 [ZMOD M]

theorem Same.symm {M p q} (h : Same M p q) : Same M q p := ⟨h.1.symm,h.2.symm⟩

theorem Same.trans {M p q r} (h : Same M p q) (g : Same M q r) : Same M p r :=
  ⟨h.1.trans g.1,h.2.trans g.2⟩

theorem Same.apply {M p q} (i : Label) (h : Same M p q) :
    Same M (move i p) (move i q) := by
  have d := h.1.sub ((Int.ModEq.refl (center i)).mul h.2)
  have y := ((Int.ModEq.refl 2).mul d).sub h.2
  exact ⟨d.add ((Int.ModEq.refl (center i)).mul y),y⟩

theorem Same.eq {M b : ℤ} {p q} (h : Same M p q) (l : Small b p) (r : Small b q)
    (room : 2*b < M) : p = q := by
  have aux {x y : ℤ} (e : x ≡ y [ZMOD M]) (hx : |x| ≤ b) (hy : |y| ≤ b) : x = y := by
    by_contra ne
    have u := abs_le.mp hx
    have v := abs_le.mp hy
    rcases lt_or_gt_of_ne ne with a|a
    · have g := Int.le_of_dvd (show 0 < y-x by omega) e.dvd
      omega
    have g := Int.le_of_dvd (show 0 < x-y by omega) e.symm.dvd
    omega
  exact Prod.ext (aux h.1 l.1 r.1) (aux h.2 l.2 r.2)

end GrowingDegree.Cover
