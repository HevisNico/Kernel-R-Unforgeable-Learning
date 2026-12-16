module

public import AndreevSieveInterval

/-! # Removing one possible least prime factor

The terms lost at p are precisely the multiples p m for which m
has no prime factor below p. Division by p changes the residue by
multiplication by the inverse of its unit class.
-/

@[expose] public section
namespace Andreev.Tower.Sieve
open Finset

variable {K : Type} [Field K] {k p : ℕ}

theorem lost {a : GroupAt k} {m : ℕ} (h : keep p a m) (no : ¬keep (p+1) a m) :
    (p+1).Prime ∧ p+1 ∣ m ∧ IsUnit ((p+1 : ℕ) : ZMod (step k)) := by
  have bad : ¬m.Coprime (p+1) := by
    intro good
    exact no ⟨by rw [Nat.factorial_succ, Nat.coprime_mul_iff_right]; exact ⟨good,h.1⟩, h.2⟩
  obtain ⟨d,hp,dm,ds⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  have big : p < d := by
    have e := h.1.of_dvd_left dm
    rwa [hp.coprime_iff_not_dvd, hp.dvd_factorial, not_le] at e
  have small := Nat.le_of_dvd (Nat.succ_pos p) ds
  have eq : d = p+1 := by omega
  subst d
  refine ⟨hp,dm,?_⟩
  obtain ⟨n,rfl⟩ := dm
  have he := h.2
  rw [Nat.cast_mul] at he
  exact (IsUnit.mul_iff.mp (he.symm ▸ a.isUnit)).1

theorem keep_mono {z : ℕ} {a : GroupAt k} {m : ℕ} (le : p ≤ z) (h : keep z a m) : keep p a m :=
  ⟨h.1.of_dvd_right (Nat.factorial_dvd_factorial le),h.2⟩

theorem passive (w : ℕ → K) (u v : ℕ)
    (no : ¬((p+1).Prime ∧ IsUnit ((p+1 : ℕ) : ZMod (step k)))) (a : GroupAt k) :
    mass p a w u v = mass (p+1) a w u v := by
  apply sum_congr rfl
  intro m _
  have eq : keep p a m ↔ keep (p+1) a m := by
    refine ⟨fun h => ?_,keep_mono (Nat.le_succ _)⟩
    by_contra miss
    obtain ⟨prime,_,unit⟩ := lost h miss
    exact no ⟨prime,unit⟩
  simp only [term, eq]

theorem keep_mul (hp : (p+1).Prime) (x : GroupAt k)
    (e : ((p+1 : ℕ) : ZMod (step k)) = x.val) (a : GroupAt k) (m : ℕ) :
    keep p a ((p+1)*m) ↔ keep p (a/x) m := by
  have co := hp.coprime_factorial_of_lt (Nat.lt_succ_self p)
  unfold keep
  rw [Nat.coprime_mul_iff_left, and_iff_right co, Nat.cast_mul, e]
  have eq : a.val = x.val * (a/x).val := by rw [← Units.val_mul, mul_div_cancel]
  exact and_congr_right fun _ => by rw [eq, Units.mul_right_inj]

theorem removed (hp : (p+1).Prime) (x : GroupAt k)
    (e : ((p+1 : ℕ) : ZMod (step k)) = x.val) (w : ℕ → K) (a : GroupAt k) (u v : ℕ) :
    mass p a w u v - mass (p+1) a w u v =
      mass p (a/x) (fun m => w ((p+1)*m)) (u/(p+1)) (v/(p+1)) := by
  have cut (m : ℕ) : term p a w m - term (p+1) a w m =
      if p+1 ∣ m then term p a w m else 0 := by
    by_cases div : p+1 ∣ m
    · have h : ¬keep (p+1) a m := by
        intro h
        have co := h.1.of_dvd_left div
        exact (hp.coprime_iff_not_dvd.mp co) (Nat.dvd_factorial hp.pos le_rfl)
      simp only [ite_eq_left div, term, ite_eq_right h, sub_zero]
    · have eq : keep p a m ↔ keep (p+1) a m := by
        refine ⟨fun h => ?_,keep_mono (Nat.le_succ _)⟩
        by_contra miss
        exact div (lost h miss).2.1
      simp only [ite_eq_right div, term, eq, sub_self]
  unfold mass
  rw [← sum_sub_distrib]
  simp_rw [cut]
  rw [← sum_filter]
  symm
  apply sum_bij (fun m _ => (p+1)*m)
  · intro m hm
    obtain ⟨lo,hi⟩ := mem_Ioc.mp hm
    refine mem_filter.mpr ⟨mem_Ioc.mpr ?_,dvd_mul_right _ _⟩
    rw [mul_comm]
    exact ⟨(Nat.div_lt_iff_lt_mul hp.pos).mp lo,(Nat.le_div_iff_mul_le hp.pos).mp hi⟩
  · intro _ _ _ _ h
    exact Nat.mul_left_cancel hp.pos h
  · intro n hn
    obtain ⟨hm,m,rfl⟩ := mem_filter.mp hn
    refine ⟨m,mem_Ioc.mpr ?_,rfl⟩
    rw [Nat.div_lt_iff_lt_mul hp.pos, Nat.le_div_iff_mul_le hp.pos, mul_comm m]
    exact mem_Ioc.mp hm
  · intro m _
    simp only [term,keep_mul hp x e]

end Andreev.Tower.Sieve
