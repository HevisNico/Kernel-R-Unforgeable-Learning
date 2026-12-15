module

public import EntropyAverage
public import EntropyShift

/-! Averaging the discarded mass over the two free seed words. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Sharp
open Binary Quartic
open scoped BigOperators Classical

variable {Q : Type} {K H N c t S b C T B : ℕ} [NeZero H]

theorem restricted_bound (P : Program (Fin (data N c)) Bit Q) (out : Q → Bit)
    {s : Words N c} (ctl : controls N c s)
    (sc : Budget K (data N c) t S b) (den : denominator (3*c) ≤ t)
    (pc : 0 < C) (cd : C ≤ t) (hh : H ≤ t) (lists : 2*H*C ≤ t)
    (miss : ratio K ^ H ≤ 1/C) (time : blocks t*B ≤ (K+1)*t*data N c)
    (U : Fin (blocks t) → Finset Q) (hw : ∀ j, (U j).card ≤ 2^S)
    (cost : Input N c → ℝ) (pos : ∀ x, 0 ≤ cost x)
    (bad : ∀ x, ¬ P.allowed B U x → 1 ≤ cost x) :
    ‖𝔼 x, character (out (P.state x (blocks t*B))) * character (evaluate N c x s)‖ ≤
      6 / C + 𝔼 x, cost x := by
  have hd := sc.large
  have hb := sc.positive
  have hn : 0 < data N c := lt_of_lt_of_le (by positivity) sc.low
  have pr : 0 < blocks t := by unfold blocks; positivity
  have : Nonempty (Fin (data N c)) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨hm,mn,rate,small⟩ := sc.free_bounds
  have hard := box_small ctl (sc.rank_size den) (by omega) sc.fit
    (by rw [add_mul]; omega) hb hm mn rate sc.space
  have h := P.mask_bound H B (free K b t) ((K+2)*t) (fun q => character (out q)) U cost
    (by positivity) (fun _ => (character.norm_apply _).le) (fun _ => (character.norm_apply _).le)
    pos bad hw (by positivity) hard
  rw [Fintype.card_fin] at h
  have fit := collision_fit hd hh cd sc.fit
  have g := penalty_bound pc hn (by omega) pr fit time small lists miss
  have a := record_bound pc cd (le_refl (2^S)) (sc.records_fit hh)
  push_cast at a
  apply h.trans
  rw [add_right_comm]
  apply add_le_add_left
  refine (add_le_add g a).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

open Full

def hitRate (P : Machine N Q) (c T : ℕ) :=
  𝔼 y, if P.answer T y = target c y then (1:ℝ) else 0

theorem full_bound (P : Machine N Q) (hc : 4 ≤ c) (en : 2*c ≤ N)
    (sc : Budget K (data N c) t S b) (den : denominator (3*c) ≤ t)
    (pc : 0 < C) (cd : C ≤ t) (hh : H ≤ t) (lists : 2*H*C ≤ t)
    (miss : ratio K ^ H ≤ 1/C) (time : blocks t*B ≤ (K+1)*t*data N c)
    (U : Fin (blocks t) → Finset Q) (hw : ∀ j, (U j).card ≤ 2^S)
    (cost : Word N → ℝ) (pos : ∀ x, 0 ≤ cost x)
    (bad : ∀ x, ¬ P.program.allowed B U x → 1 ≤ cost x) :
    hitRate P c (blocks t*B) ≤ 1/2 + 4/C + 𝔼 x, cost x := by
  let L := P.lift hc en
  let v (s : Words N c) (x : Input N c) := cost ((splitWord hc en).symm (s,x))
  let T := blocks t*B
  have aux (s : Words N c) : 2 * L.hit T s - 1 ≤
      6 / (C:ℝ) + (𝔼 x, v s x) + (if ¬controls N c s then (1:ℝ) else 0) := by
    by_cases h : controls N c s
    · simp only [h,not_true_eq_false,ite_false,add_zero]
      refine (advantage L s T).trans (restricted_bound (L.machine s) (L.label s)
        h sc den pc cd hh lists miss time U hw (v s) (fun _ => pos _) ?_)
      intro x hx
      apply bad
      intro allowed
      apply hx
      intro j
      have e := faithful P.program hc en ((splitWord hc en).symm (s,x)) ((j.val+1)*B)
      rw [Equiv.apply_symm_apply] at e
      exact e.symm ▸ allowed j
    rw [ite_eq_left h]
    have u : L.hit T s ≤ 1 := Finset.expect_le Finset.univ_nonempty fun _ _ => by
      split <;> norm_num
    have vp : 0 ≤ 𝔼 x, v s x := Finset.expect_nonneg fun _ _ => pos _
    linarith [show (0:ℝ) ≤ 6/C by positivity]
  have av := Finset.expect_le_expect (s := Finset.univ) fun s _ => aux s
  rw [Finset.expect_sub_distrib,← Finset.mul_expect,Fintype.expect_const,
    Finset.expect_add_distrib,Finset.expect_add_distrib,Fintype.expect_const] at av
  have cn : C ≤ N := cd.trans ((Nat.lt_two_pow_self.le.trans sc.reserve.2).trans
    (((Nat.le_mul_of_pos_left _ (by positivity)).trans sc.low).trans
      (by have := (data_length hc en).1; omega)))
  have error := (simultaneous_trees hc en).trans (div_le_div_of_nonneg_left
    (by norm_num) (by positivity : 0 < (C:ℝ)) (by exact_mod_cast cn))
  rw [Sampling.indicator] at error
  have err : (𝔼 s : Words N c, if ¬controls N c s then (1:ℝ) else 0) ≤ 2/C := by
    refine le_trans ?_ error
    refine Finset.expect_le_expect fun s _ => ?_
    by_cases h : controls N c s <;> simp [h]
  have eq : hitRate P c T = 𝔼 s, L.hit T s := by
    unfold hitRate Strategy.hit
    refine uniform hc en _ _ fun y => ?_
    simp only [L,Machine.lift,Strategy.answer,faithful,Machine.answer,target,
      dite_eq_left (show 4 ≤ c ∧ 2*c ≤ N from ⟨hc,en⟩)]
  have vv := uniform hc en cost v (fun y => by simp [v])
  rw [← vv,← eq] at av
  have avg := av.trans (add_le_add_right err _)
  have vp : 0 ≤ 𝔼 x, cost x := Finset.expect_nonneg fun x _ => pos x
  change hitRate P c T ≤ _
  rw [add_right_comm (6/(C:ℝ)),show (6:ℝ)/C + 2/C = 2*(4/C) by ring] at avg
  linarith

end ProbeBounds.Time.Sharp
