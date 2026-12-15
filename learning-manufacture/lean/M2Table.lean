module

public import M2Rails

/-! Each solution to the binary gates has a unique selected cell in every table. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Deletion
open Binary Quartic
open scoped BigOperators Classical

namespace Board
variable {X J I O : Type} {B : Board X J I O} {x : I → Trit} {y : O → Trit}

def values (B : Board X J I O) (w : X → Digit) : RVar X J → ℕ
  | .inl b => b.toNat
  | .inr (.inl a) => hit w a
  | .inr (.inr (.inl (i,t))) => if (w i).val < t.val then 1 else 0
  | .inr (.inr (.inr j)) => hit w (B.dst j) - hit w (B.src j)

theorem realize {w : X → Digit} (ok : B.Sat x y w) : (B.wired x y).valid (B.values w) := by
  apply (B.rules_iff _ _ _).mpr
  refine ⟨?_,rfl,rfl,?_,?_,?_,?_,ok.2.1,ok.2.2⟩
  · rintro (b|a|⟨i,t⟩|j)
    · exact b.toNat_le
    · simp [values,hit]; split <;> omega
    · simp [values]; split <;> omega
    simp only [values,hit]
    split_ifs <;> omega
  · intro i; simp [values]
  · intro i
    change (if (w i).val < 9 then 1 else 0) = 1
    rw [ite_eq_left (w i).isLt]
  · intro i d
    simp only [values,hit,Fin.val_castSucc,Fin.val_succ]
    simp only [Fin.ext_iff]
    split_ifs <;> omega
  intro j
  exact Nat.add_sub_of_le (ok.1 j)

theorem one_choice (b : Digit → ℕ) (u : Fin 10 → ℕ)
    (lo : u 0 = 0) (hi : u 9 = 1) (step : ∀ i : Digit, u i.castSucc + b i = u i.succ) :
    ∃ d : Digit, ∀ i, b i = if d = i then 1 else 0 := by
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => step i)
  rw [Finset.sum_add_distrib] at eq
  have e : (∑ i : Digit, b i) = 1 := by
    have a := Fin.sum_univ_succ u
    have z := Fin.sum_univ_castSucc u
    rw [lo] at a
    change _ = _ + u 9 at z
    rw [hi] at z
    rw [zero_add] at a
    exact Nat.add_left_cancel (eq.trans (a.symm.trans z))
  obtain ⟨d,hd⟩ : ∃ d, b d ≠ 0 := by
    by_contra! h
    simp [h] at e
  have le := Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ d)
  refine ⟨d,fun i => ?_⟩
  split
  next h => subst i; omega
  next h =>
    have v := Finset.sum_le_sum_of_subset_of_nonneg (f := b)
      (Finset.subset_univ {d,i}) (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair h] at v
    omega

theorem recover {v : RVar X J → ℕ} (ok : (B.wired x y).valid v) :
    ∃ w, B.Sat x y w ∧ v = B.values w := by
  have h := (B.rules_iff _ _ _).mp ok
  choose w hw using fun i => one_choice (fun d => v (bit (i,d))) (fun t => v (prefixBit i t))
    (h.start i) (h.top i) (h.step i)
  have e (a : Cell X) : v (bit a) = hit w a := hw a.1 a.2
  have sat : B.Sat x y w := by
    refine ⟨fun j => ?_,fun i z => ?_,fun o => ?_⟩
    · rw [← e,← e,← h.imp]; omega
    · rw [← e,h.read]
    rw [← e,h.pin]
  refine ⟨w,sat,?_⟩
  have g := (B.rules_iff _ _ _).mp (realize sat)
  funext t
  rcases t with (_|_)|a|⟨i,d⟩|j
  · exact h.nil
  · exact h.one
  · exact e a
  · change v (prefixBit i d) = B.values w (prefixBit i d)
    induction d using Fin.induction with
    | zero => rw [h.start,g.start]
    | succ d ih =>
      rw [← h.step,← g.step,ih,e]
      rfl
  change v (slack j) = hit w (B.dst j) - hit w (B.src j)
  rw [← e,← e,← h.imp]
  omega

end Board

end ProbeBounds.Time.Deletion
