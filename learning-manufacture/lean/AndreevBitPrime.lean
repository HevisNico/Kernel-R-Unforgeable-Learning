module

public import AndreevBitArithmetic
public import AndreevPrimeSearch

/-! # Exact complexity criterion for the field selector

The size parameters are supplied as stacks, with one mark per wire.
The search tests all integers through the specified clock. It returns
the least admissible prime, independently of the size of that clock,
as soon as the clock is sufficient. The converse uses the divisibility
constraint on the output at wire counts that are powers of three.
-/

@[expose] public section
namespace Andreev.BitProgram.Fast
open Tower Families

variable {A : Type} [Width A] {f g : A → ℕ}

theorem max (hf : Fast f) (hg : Fast g) : Fast (fun x => Max.max (f x) (g x)) :=
  ((hf.le hg).cond hg hf).congr fun x => by split <;> omega

/-- Tripling stops when the target is reached. The counter never
exceeds three times the target, apart from the initial 1. -/
theorem round : Fast (fun m : ℕ => 3 ^ Nat.clog 3 m) := by
  let body : ℕ × ℕ × ℕ → ℕ := fun x => if x.2.2 < x.1 then x.2.2 * 3 else x.2.2
  have work : Fast body := by
    have r : Fast (fun x : ℕ × ℕ × ℕ => x.2.2) := snd.comp snd
    exact (r.lt fst).cond (r.mul (constNat 3)) r
  let u (m i : ℕ) := 3 ^ min i (Nat.clog 3 m)
  have step (m i : ℕ) (_ : i < m) : body (m, i, u m i) = u m (i+1) := by
    by_cases h : i < Nat.clog 3 m
    · have hlt : 3^i < m := lt_of_not_ge (fun e => h.not_ge (Nat.clog_le_of_le_pow e))
      simp only [body, u, min_eq_left h.le, min_eq_left (show i + 1 ≤ Nat.clog 3 m from h), ite_eq_left hlt, pow_succ]
    · have hle := Nat.le_of_not_gt h
      have hm := Nat.le_pow_clog (by decide : 1 < 3) m
      simp only [body, u, min_eq_right hle, min_eq_right (Nat.le_succ_of_le hle),
        ite_eq_right hm.not_gt]
  have bounded (m j : ℕ) (h : bits m ≤ j) (i : ℕ) (_ : i ≤ m) :
      bits (u m i) ≤ 3*j+2 := by
    rw [nat_bits] at h ⊢
    have low : u m i ≤ 3 ^ Nat.clog 3 m := Nat.pow_le_pow_right (by decide) (min_le_right _ _)
    by_cases two : 1 < m
    · have hi := Nat.pow_pred_clog_lt_self (by decide : 1 < 3) two
      have e : 3 ^ Nat.clog 3 m = 3 ^ (Nat.clog 3 m).pred * 3 := by
        rw [← pow_succ, ← Nat.succ_eq_add_one,
          Nat.succ_pred_eq_of_pos (Nat.clog_pos (by decide : 1 < 3) two)]
      omega
    · have z : Nat.clog 3 m = 0 := Nat.eq_zero_of_le_zero
        (Nat.clog_le_of_le_pow (by simp; omega))
      rw [z, pow_zero] at low
      omega
  apply (iterate id' (constNat 1) work u (fun _ => by simp [u]) step
    ((Poly.linear.scale 3).add (.const 2)) bounded).congr
  intro m
  have h : Nat.clog 3 m ≤ m := Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide)).le
  simp [u, min_eq_right h]

theorem orbit : Fast (fun z : ℕ × ℕ => Tower.orbit z.1 z.2) :=
  round.comp ((constNat 3).max ((((constNat 3).mul fst).add (constNat 1)).max snd))

theorem threshold : Fast (fun z : ℕ × ℕ => Tower.threshold z.1 z.2) :=
  (((constNat 6528).mul (inc.comp fst)).mul (orbit.pow 2)).pow 2

theorem dimension : Fast (fun z : ℕ × ℕ => dim (z.1+1) (Tower.orbit z.1 z.2)) :=
  inc.comp (((constNat 14).mul (inc.comp fst)).mul orbit)

theorem candidate :
    Fast (fun z : (ℕ × ℕ) × ℕ => decide (eligible z.1.1 z.1.2 z.2)) := by
  apply ((prime.comp snd).and (((threshold.comp fst).lt snd).and
    (((constNat 4).mul (orbit.comp fst)).dvd (dec.comp snd)))).congr
  intro x
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, eligible, Nat.pred_eq_sub_one]

theorem budget (c L : ℕ) : Fast (fun z : ℕ × ℕ => Tower.budget z.1 z.2 c L) :=
  (constNat c).mul (((constNat 12).mul (((constNat 528768).mul
    ((inc.comp (fst.add snd)).pow 3)).pow 2)).pow L)

theorem field {c L : ℕ} (h : Estimate c L) : Fast (fun z : ℕ × ℕ => Tower.field z.1 z.2) := by
  apply ((inc.comp (budget c L)).search candidate).congr
  intro z
  apply first_spec _ _ (Nat.lt_succ_of_le (polynomial h _ _)) (decide_eq_true (correct _ _))
  exact fun _ lt he => lt.not_ge (least (of_decide_eq_true he))

/-- Even the output lengths along a single subsequence force the
restricted number-theoretic bound. -/
theorem necessary (h : Poly (fun v => Tower.field v 0)) : ∃ c L, Estimate c L := by
  obtain ⟨c, L, le⟩ := h
  refine ⟨c, L, fun k => ?_⟩
  let v := 3 ^ k
  obtain ⟨hp, _, div⟩ := correct v 0
  obtain ⟨⟨j, he⟩, _, lo, _⟩ := orbit_spec v 0
  have e : step k = 4 * (3^(k+1)) := by unfold step; ring
  have lt : 3^k < 3^j := by rw [← he]; change v < _; omega
  have hj : k+1 ≤ j := Nat.lt_of_not_ge fun ge => lt.not_ge
    (Nat.pow_le_pow_right (by decide) ge)
  have hd : step k ∣ 4 * Tower.orbit v 0 := by
    rw [e, he]
    exact Nat.mul_dvd_mul_left _ (pow_dvd_pow _ hj)
  have pos : 0 < 3^k := Nat.pow_pos (by decide)
  have hl : v+1 ≤ step k := by unfold step v; omega
  exact ⟨_, hp, hd.trans div, (le v).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hl L))⟩

theorem field_iff :
    Fast (fun z : ℕ × ℕ => Tower.field z.1 z.2) ↔ ∃ c L, Estimate c L := by
  constructor
  · intro h
    obtain ⟨_, p, _, hp, bound⟩ := h
    apply necessary
    apply (poly_comp hp (Poly.linear.add (.const 2))).mono
    intro i
    have h := (bound (i,0) (i+2) (by simp)).2
    exact (Nat.le_succ _).trans h
  · rintro ⟨c, L, h⟩
    exact field h

end Andreev.BitProgram.Fast
