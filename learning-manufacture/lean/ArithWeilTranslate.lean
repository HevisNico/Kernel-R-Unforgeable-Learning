module

public import ArithWeilLevels

/-! Translate by a simple root in an extension. Base field points satisfy a common translated Frobenius equation. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


open Polynomial Exposure
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {m t : ℕ}
variable {M : Type} [Field M] [Fintype M] [Algebra K M] {f : K[X]} {a : M}

theorem level_count (ho : ringChar K ≠ 2) (hf : f.natDegree ≤ m)
    (ha : (f.map (algebraMap K M)).eval a = 0)
    (hu : (derivative (f.map (algebraMap K M))).eval a ≠ 0)
    (ht : 32*(m+1) ≤ t) (ht' : t^2 ≤ Fintype.card K) {c : ℤ} (hc : c ≠ 0) :
    (level f c).card*(2*t) ≤ Fintype.card K * (t+32*(m+1)+m+1) := by
  obtain ⟨p,hp⟩ := CharP.exists K
  obtain ⟨n,hpn,hq⟩ := FiniteField.card K p
  let : Fact p.Prime := ⟨hpn⟩
  let : CharP M p := CharP.of_ringHom_of_ne_zero (algebraMap K M) p hpn.ne_zero
  have hd : X ∣ taylor a (f.map (algebraMap K M)) := by
    rw [X_dvd_iff,taylor_coeff_zero,ha]
  obtain ⟨g,hg⟩ := hd
  have hn : g.eval 0 ≠ 0 := by
    rw [← taylor_coeff_one,hg,coeff_X_mul g 0,coeff_zero_eq_eval_zero] at hu
    exact hu
  have hl : (X*g).natDegree ≤ m := by
    rw [← hg,natDegree_taylor,natDegree_map]
    exact hf
  let e := fun x : K => algebraMap K M x - a
  have hi : Function.Injective e := fun _ _ h =>
    (algebraMap K M).injective (sub_left_inj.mp h)
  obtain ⟨hD,hB⟩ := room ht ht'
  rw [← card_image_of_injective _ hi]
  apply count hl hn hq hD hB _ (a-a^Fintype.card K) (c:M)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  have h : quadraticChar K (f.eval x) = c := (mem_filter.mp hx).2
  have hz : f.eval x ≠ 0 := fun h₀ => hc (h.symm.trans (quadraticChar_eq_zero_iff.mpr h₀))
  have he : (X*g).eval (e x) = algebraMap K M (f.eval x) := by
    rw [← hg,taylor_eval,show e x + a = algebraMap K M x from sub_add_cancel _ _,eval_map_apply]
  refine ⟨?_,?_,?_⟩
  · unfold e
    rw [hq,sub_pow_char_pow,← map_pow,← hq,FiniteField.pow_card]
    ring
  · rw [he]
    exact (map_ne_zero_iff _ (algebraMap K M).injective).mpr hz
  rw [he,← map_pow,← quadraticChar_eq_pow_of_char_ne_two' ho,h,map_intCast]

end Arithmetic.Weil
