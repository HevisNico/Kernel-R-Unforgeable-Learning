module

public import TripleDigits

/-! A cover of the complete incidence pattern with three variable
classes and four row types. A fixed extra reflection restores the
congruence class of every frame. -/
@[expose] public section
namespace GrowingDegree.Triple.Digits
open Cover Sheets

variable {b s : ℕ}

def view (v : State b s) (t : Point) := mix (expand (1,0) v.1) (expand (0,1) v.2) t

theorem turn_view (hb : 2 ≤ b) {i j : Label} (hi : Legal b i) (hj : Legal b j)
    (v : State b s) (t : Point) :
    Same (M b s) (view (turn hb i j v) t) (move i (move j (view v t))) := by
  have h := reduce hb hi hj (1,0) (.inl rfl) v.1
  have g := reduce hb hi hj (0,1) (.inr rfl) v.2
  have lin (k : Label) (u w : Point) : move k (mix u w t) = mix (move k u) (move k w) t := by
    ext <;> simp only [move,delta,mix] <;> ring
  unfold view
  rw [lin,lin]
  exact ⟨(h.1.mul (Int.ModEq.refl t.1)).add (g.1.mul (Int.ModEq.refl t.2)),
    (h.2.mul (Int.ModEq.refl t.1)).add (g.2.mul (Int.ModEq.refl t.2))⟩

theorem normalize (v : State b s) : ∃ t, Same (M b s) (view v t) start := by
  let a := expand (1,0) v.1
  let u := expand (0,1) v.2
  let d := a.1*u.2-a.2*u.1
  have odd : IsCoprime d (b:ℤ) := by
    refine ⟨1,-((v.1.1.val:ℤ)+v.2.2.val+b*v.1.1.val*v.2.2.val-b*v.1.2.val*v.2.1.val),?_⟩
    simp only [d,a,u,expand]; ring
  have co : IsCoprime d (M b s) := by
    rw [M,← pow_succ']; exact odd.pow_right
  obtain ⟨z,w,eq⟩ := co
  refine ⟨(z*u.2,-z*a.2),?_⟩
  change Same (M b s) (mix a u (z*u.2,-z*a.2)) (1,0)
  constructor
  · rw [Int.modEq_iff_dvd]
    refine ⟨w,?_⟩
    simp only [mix]
    unfold d at eq
    linarith
  · simp only [mix,Int.modEq_iff_dvd]
    ring_nf
    exact dvd_zero _

def sheets (b s : ℕ) (h : b = 2 ∨ b = 3) : Sheets (State b s) :=
  fun i a =>
    let hb : 2 ≤ b := by omega
    ⟨turn hb ref (tag i a),turn hb (tag i a) ref,
      inverse hb (ref_ok b) (tag_ok h i a),inverse hb (tag_ok h i a) (ref_ok b)⟩

theorem good (h : b = 2 ∨ b = 3) {bound : ℤ} (room : bound < 2*(2:ℤ)^s) :
    Good (sheets b s h) bound := by
  have hb : 2 ≤ b := by omega
  have h' : (2:ℤ) ≤ b := by exact_mod_cast hb
  intro x
  obtain ⟨t,base⟩ := normalize x
  refine ⟨M b s,fun y => view y t,fun y => move ref (view y t),room.trans_le ?_,base,?_⟩
  · exact mul_le_mul h' (pow_le_pow_left₀ (by decide) h' _) (by positivity) (by positivity)
  intro i a y
  have e := (turn_view hb (ref_ok b) (tag_ok h i a) y t).apply ref
  rw [twice] at e
  exact e

def index (b s : ℕ) : State b s ≃ Fin (b^(4*s)) :=
  ((Equiv.prodCongr finProdFinEquiv finProdFinEquiv).trans finProdFinEquiv).trans
    (finCongr (by rw [← pow_add,← pow_add]; congr 1; omega))

end GrowingDegree.Triple.Digits
