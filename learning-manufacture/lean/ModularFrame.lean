module

public import ConeMoves
public import Mathlib.RingTheory.Coprime.Lemmas

/-! States are matrices congruent to the identity modulo two. Their
four half-entries are ordinary bounded natural numbers. -/
@[expose] public section
namespace GrowingDegree.Cover

abbrev Digit (s : ℕ) := Fin (2^s)
abbrev Column (s : ℕ) := Digit s × Digit s
abbrev Frame (s : ℕ) := Column s × Column s
def modulus (s : ℕ) : ℤ := 2*2^s
variable {s : ℕ}

def half (s : ℕ) (x : ℤ) : Digit s :=
  ⟨((x/2) % (2^s:ℤ)).toNat,by
    have e := Int.emod_lt_of_pos (x/2) (by positivity : 0 < (2:ℤ)^s)
    have h := Int.emod_nonneg (x/2) (by positivity : (2:ℤ)^s ≠ 0)
    have g : (↑(2^s:ℕ):ℤ) = 2^s := by simp
    omega⟩

def expand (c : Point) (v : Column s) : Point :=
  (c.1+2*v.1.val,c.2+2*v.2.val)

def encode (s : ℕ) (p : Point) : Column s := (half s p.1,half s p.2)

private theorem round_trip (s : ℕ) (x c : ℤ) (h : x%2 = c) :
    c + 2*(half s x).val ≡ x [ZMOD modulus s] := by
  rw [Int.modEq_iff_dvd]
  refine ⟨x/2/2^s,?_⟩
  simp only [half,modulus,Int.toNat_of_nonneg (Int.emod_nonneg (x/2)
    (by positivity : (2:ℤ)^s ≠ 0))]
  have e := Int.emod_add_mul_ediv (x/2) (2^s)
  have f := Int.emod_add_mul_ediv x 2
  linarith

def shift (i : Label) (v : Frame s) : Frame s :=
  (encode s (move i (expand (1,0) v.1)),encode s (move i (expand (0,1) v.2)))

private theorem reduce (i : Label) (c : Point) (hc : c = (1,0) ∨ c = (0,1))
    (v : Column s) :
    Same (modulus s) (expand c (encode s (move i (expand c v)))) (move i (expand c v)) := by
  let x := expand c v
  have y : (move i x).2 % 2 = c.2 := by
    change (2 * delta i x - (c.2+2*v.2.val)) % 2 = c.2
    rcases hc with rfl|rfl <;> simp only <;> omega
  have z : (move i x).1 % 2 = c.1 := by
    have e : (move i x).1 = c.1 + 2*((v.1.val:ℤ) + center i*(delta i x - x.2)) := by
      unfold move delta x expand; simp only; ring
    rw [e]
    rcases hc with rfl|rfl <;> simp only <;> omega
  exact ⟨round_trip s _ _ z,round_trip s _ _ y⟩

def mix (u v t : Point) : Point :=
  (u.1*t.1 + v.1*t.2,u.2*t.1 + v.2*t.2)

def view (v : Frame s) (t : Point) := mix (expand (1,0) v.1) (expand (0,1) v.2) t

theorem shift_view (i : Label) (v : Frame s) (t : Point) :
    Same (modulus s) (view (shift i v) t) (move i (view v t)) := by
  have h := reduce i (1,0) (.inl rfl) v.1
  have g := reduce i (0,1) (.inr rfl) v.2
  have lin (u w : Point) : move i (mix u w t) = mix (move i u) (move i w) t := by
    ext <;> simp only [move,delta,mix] <;> ring
  unfold view
  rw [lin]
  exact ⟨(h.1.mul (Int.ModEq.refl t.1)).add (g.1.mul (Int.ModEq.refl t.2)),
    (h.2.mul (Int.ModEq.refl t.1)).add (g.2.mul (Int.ModEq.refl t.2))⟩

theorem normalize (v : Frame s) : ∃ t, Same (modulus s) (view v t) start := by
  let a := expand (1,0) v.1
  let b := expand (0,1) v.2
  let d := a.1*b.2-a.2*b.1
  have odd : IsCoprime d 2 := by
    refine ⟨1,-((v.1.1.val:ℤ)+v.2.2.val+2*v.1.1.val*v.2.2.val-2*v.1.2.val*v.2.1.val),?_⟩
    simp only [d,a,b,expand]; ring
  have co : IsCoprime d (modulus s) := by
    rw [modulus,← pow_succ']; exact odd.pow_right
  obtain ⟨u,w,eq⟩ := co
  refine ⟨(u*b.2,-u*a.2),?_⟩
  change Same (modulus s) (mix a b (u*b.2,-u*a.2)) (1,0)
  constructor
  · rw [Int.modEq_iff_dvd]
    refine ⟨w,?_⟩
    simp only [mix]
    unfold d at eq
    linarith
  · simp only [mix,Int.modEq_iff_dvd]
    ring_nf
    exact dvd_zero _

private theorem recover {c : ℤ} {x y : Digit s}
    (h : c+2*x.val ≡ c+2*y.val [ZMOD modulus s]) : x = y := by
  have a : (x.val:ℤ) < 2^s := by exact_mod_cast x.isLt
  have b : (y.val:ℤ) < 2^s := by exact_mod_cast y.isLt
  apply Fin.ext
  by_contra ne
  unfold modulus at h
  rcases lt_or_gt_of_ne ne with g|g
  · have u := Int.le_of_dvd (show 0 < (c+2*y.val)-(c+2*x.val) by omega) h.dvd
    omega
  have u := Int.le_of_dvd (show 0 < (c+2*x.val)-(c+2*y.val) by omega) h.symm.dvd
  omega

private theorem recover_column (c : Point) {u v : Column s}
    (h : Same (modulus s) (expand c u) (expand c v)) : u = v :=
  Prod.ext (recover h.1) (recover h.2)

theorem shift_twice (i : Label) (v : Frame s) : shift i (shift i v) = v := by
  have e (c : Point) (hc : c = (1,0) ∨ c = (0,1)) (u : Column s) :
      encode s (move i (expand c (encode s (move i (expand c u))))) = u := by
    apply recover_column c
    have g := (reduce i c hc u).apply i
    rw [twice] at g
    exact (reduce i c hc _).trans g
  exact Prod.ext (e _ (.inl rfl) _) (e _ (.inr rfl) _)

end GrowingDegree.Cover
