module

public import CubeWord

/-! The three slots of every chain row and of the central row.
Every noncentral variable always appears in the same slot. -/
@[expose] public section
namespace GrowingDegree.Cube
open Words Chains

abbrev Old (l : ℕ) := Option (Fin l × Fin 6)
abbrev Holes (l : ℕ) := Option ((Fin l × Fin 6) × Fin 2)
variable {l : ℕ}

def prev (t : Fin 6) : Fin (l+1) → Old l :=
  Fin.cases none (fun i => some (i,t))

def line (i : Fin l) (a : Fin 4) : Fin 3 → Old l :=
  ![![prev 0 i.castSucc,some (i,2),some (i,3)],
    ![some (i,0),some (i,2),some (i,3)],
    ![some (i,4),some (i,5),some (i,1)],
    ![some (i,4),some (i,5),prev 1 i.castSucc]] a

def core : Core l → Fin 3 → Old l
  | none => ![prev 0 (Fin.last l),none,prev 1 (Fin.last l)]
  | some (i,a) => line i a

def column (t : Fin 6) : Fin 3 := ![0,2,1,2,0,1] t

theorem prev_some {t u : Fin 6} {i : Fin (l+1)} {k : Fin l}
    (h : prev t i = some (k,u)) : i = k.succ ∧ t = u := by
  cases i using Fin.cases with
  | zero => contradiction
  | succ j =>
    simp [prev] at h
    rw [h.1,h.2]; exact ⟨rfl,rfl⟩

theorem last (hl : 0 < l) (t : Fin 6) :
    prev t (Fin.last l) = some (⟨l-1,by omega⟩,t) := by
  have e : Fin.last l = (⟨l-1,by omega⟩ : Fin l).succ := Fin.ext (by simp; omega)
  rw [e]; simp [prev]

theorem fixed_column {j : Core l} {a : Fin 3} {v : Fin l × Fin 6}
    (h : core j a = some v) : column v.2 = a := by
  obtain ⟨k,t⟩ := v
  rcases j with _|⟨i,u⟩
  · fin_cases a
    · have e := (prev_some (i := Fin.last l) (t := 0) h).2; subst t; rfl
    · contradiction
    have e := (prev_some (i := Fin.last l) (t := 1) h).2; subst t; rfl
  fin_cases u <;> fin_cases a <;>
    first
    | exact (congrArg (fun z : Fin l × Fin 6 => column z.2) (Option.some.inj h)).symm
    | (have e := (prev_some (i := i.castSucc) (t := 0) h).2; subst t; rfl)
    | (have e := (prev_some (i := i.castSucc) (t := 1) h).2; subst t; rfl)

theorem one_zero (hl : 0 < l) (j : Core l) :
    ∃ b, ∀ a, core j a = none → a = b := by
  rcases j with _|⟨i,u⟩
  · refine ⟨1,fun a => ?_⟩
    fin_cases a <;> simp [core,last hl]
  fin_cases u
  · exact ⟨0,fun a => by fin_cases a <;> first | exact fun _ => rfl | exact fun e => nomatch e⟩
  · exact ⟨0,fun a => by fin_cases a <;> exact fun e => nomatch e⟩
  · exact ⟨0,fun a => by fin_cases a <;> exact fun e => nomatch e⟩
  exact ⟨2,fun a => by fin_cases a <;> first | exact fun _ => rfl | exact fun e => nomatch e⟩

theorem unique_slots (hl : 0 < l) (j : Core l) : Function.Injective (core j) := by
  intro a b h
  cases e : core j b with
  | none =>
    obtain ⟨i,t⟩ := one_zero hl j
    exact (t a (h.trans e)).trans (t b e).symm
  | some v => exact (fixed_column (h.trans e)).symm.trans (fixed_column e)

theorem not_self (i : Fin l) (t : Fin 6) : prev t i.castSucc ≠ some (i,t) := by
  intro e
  have g := (prev_some e).1
  have k := congrArg Fin.val g
  simp at k

theorem lines {i k : Fin l} {a b : Fin 4} (eq : line i a = line k b) :
    i = k ∧ a = b := by
  have mid := congrFun eq 1
  have u := congrFun eq 0
  have v := congrFun eq 2
  fin_cases a <;> fin_cases b <;>
    simp [line] at mid u v ⊢ <;> subst k <;> simp_all [not_self,Ne.symm (not_self _ _)]

theorem ordered_inj : Function.Injective (@core l) := by
  rintro (_|⟨i,a⟩) (_|⟨k,b⟩) h
  · rfl
  · have e := congrFun h 1
    fin_cases b <;> contradiction
  · have e := congrFun h 1
    fin_cases a <;> contradiction
  obtain ⟨rfl,rfl⟩ := lines (i := i) (a := a) (k := k) (b := b) h
  rfl

end GrowingDegree.Cube
