module

public import CoverWalk
public import RankedBall

/-! A short collision would put a single integral point in two
incompatible cones. -/
@[expose] public section
namespace GrowingDegree.Cover.Chart
open TriSum
variable {n m s r R : ℕ} {H : Host n m} {k j : Fin m} {v : Fin n}

def radius (d : ℕ) : ℤ := (2^25)^d

theorem grow {p : Point} {d : ℕ} (i : Label) (h : Small (radius d) p) :
    Small (radius (d+1)) (move i p) := by
  rw [radius,pow_succ']
  exact size i h

theorem reach (C : Chart H s) (ne : k ≠ j) (h : Near H j {k} r v) :
    ∃ p, C.Lift j k (.inr v) p ∧ Small (radius (2*r+1)) p := by
  induction h with
  | @root r i =>
    have g : Small (radius (2*r)) start := by
      have u : (1:ℤ) ≤ radius (2*r) := one_le_pow₀ (by norm_num)
      simp [Small,start,u,le_trans (by decide : (0:ℤ) ≤ 1) u]
    exact ⟨_,Lift.advance .root (.down ne.symm i),grow _ g⟩
  | @step d l fresh a b _ ih =>
    obtain ⟨p,hp,bound⟩ := ih
    have nl : l ≠ k := by simpa using fresh
    rw [show 2*(d+1)+1 = 2*d+1+1+1 by omega]
    exact ⟨_,(hp.advance (.up nl a)).advance (.down nl b),grow _ (grow _ bound)⟩

theorem endpoint (C : Chart H s) (ne : k ≠ j) {a : Fin 5}
    (h : Near H j {k} (R+1) (H k a)) (t : Point)
    (base : Same (modulus s) (view (C.row j).2 t) start) :
    ∃ p, Same (modulus s) (view (C.row k).2 t) p ∧
      Small (radius (2*(R+1)+1+1)) p ∧ Cone (C.label k a) p := by
  obtain ⟨q,hq,u⟩ := C.reach ne h
  have g := (hq.congruent t base).apply (C.label k a)
  have e : C.frame (.inr (H k a)) = shift (C.label k a) (C.row k).2 :=
    congrArg Prod.snd (C.rule k a)
  rw [e] at g
  have aux := (shift_view (C.label k a) (C.row k).2 t).apply (C.label k a)
  rw [twice] at aux
  exact ⟨_,aux.symm.trans g,grow _ u,enter _ _ (hq.last rfl)⟩

theorem clean (C : Chart H s) (room : 25*(2*(R+1)+1+1) < s) : Clean H j R := by
  intro k ne a b ha hb
  obtain ⟨t,base⟩ := normalize (C.row j).2
  obtain ⟨p,hp,sp,cp⟩ := C.endpoint ne ha t base
  obtain ⟨q,hq,sq,cq⟩ := C.endpoint ne (hb.extend (by rfl) (by omega : R ≤ R+1)) t base
  have size : 2*radius (2*(R+1)+1+1) < modulus s := by
    rw [radius,modulus,← pow_mul]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by decide) room) (by decide)
  have pq := (hp.symm.trans hq).eq sp sq size
  subst q
  exact congrArg Prod.snd (unique cp cq)

theorem separated (C : Chart H s) : Oriented.Separated H := by
  intro k a ha l e
  have g := congrArg C.vertex e
  rw [C.rule,C.rule] at g
  have z := (Prod.mk.inj g).1
  omega

end GrowingDegree.Cover.Chart
