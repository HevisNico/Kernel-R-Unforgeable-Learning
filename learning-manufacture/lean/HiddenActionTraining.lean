import HiddenActionNetwork

/-!
# Learning the two swapped downstream gain pairs

The first eight steps retain the residual charge, with its proved bound.
The ninth step is what returns all three cells in a copy to exact rest.
-/

noncomputable section

namespace HiddenAction

structure Covers (s : Copy) (d : Plan) : Prop where
  up : Valid s.U
  side : Valid s.V
  output : Valid s.R
  proj : s.map Cell.d = d

def bits (d : Plan) (m : Lines) : Trio Bool :=
  ⟨(outMask d m).1, (outMask d m).2, flag (pair d.R (outMask d m))⟩

theorem realize_row {s : Copy} {d : Plan} {m : Lines} (hc : Covers s d) (he : Eligible d m) :
    ∃ o t, Step s m o t ∧ Covers t (next d m) ∧ o.map Option.isSome = bits d m := by
  obtain ⟨hu,hv,hr,rfl⟩ := hc
  obtain ⟨u,a,A⟩ := up_row hu he.1
  obtain ⟨v,b,B⟩ := up_row hv he.2.1
  have hm : mask (links u v) = outMask (s.map Cell.d) m := Prod.ext A.mask_eq B.mask_eq
  have ht : Narrow (links u v) := by
    intro x y hx hy
    have hh : outMask (s.map Cell.d) m = both := by
      rw [← hm, mask, hx, hy]
      rfl
    obtain ⟨ha,hb⟩ := he.2.2.2 hh
    exact ⟨A.delayed ha hx, B.delayed hb hy⟩
  obtain ⟨r,c,C⟩ := down_row hr A.arrival B.arrival ht (by rw [hm]; exact he.2.2.1)
  refine ⟨⟨u,v,r⟩,⟨a,b,c⟩,⟨A.slot,B.slot,C.slot⟩,
    ⟨A.slot.finish,B.slot.finish,C.slot.finish,?_⟩,?_⟩
  · exact Trio.ext (by simpa only [mask_drive] using! A.doses)
      (by simpa only [mask_drive] using! B.doses)
      (by simpa only [hm] using! C.doses)
  · exact Trio.ext (by simpa only [mask_drive] using! A.fires)
      (by simpa only [mask_drive] using! B.fires)
      (by simpa only [hm] using! C.fires)

theorem realize_rows {d : Plan} {s : Copy} (w : List Lesson) (hc : Covers s d)
    (ht : checkRows d w = true) :
    ∃ l t, Trace Step s (w.map lines) l t ∧ Covers t (learn d w) := by
  induction w generalizing d s with
  | nil => exact ⟨_,_,.nil _,hc⟩
  | cons a w ih =>
    rw [checkRows, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨o,t,hs,hc',_⟩ := realize_row hc ht.1
    obtain ⟨l,u,h,k⟩ := ih hc' ht.2
    exact ⟨_,_,.cons hs h,k⟩

def birth : Copy := ready.map rest
def learned (x : Bool) : Copy := (trained x).map rest

theorem birth_valid : Covers birth ready :=
  ⟨valid_rest (by decide),valid_rest (by decide),valid_rest (by decide),rfl⟩

theorem Slot.after_spike {c c' : Cell} {i : Input} {o : Spike}
    (h : Slot c i o c') (ho : o.isSome = true) : c' = rest c'.d := by
  refine Cell.ext rfl ?_ h.finish.recovery
  have he := h.events
  generalize c'.x = x at *
  cases he with
  | silent => contradiction
  | fires => rfl

theorem learn_copy (x : Bool) :
    ∃ l, Trace Step birth ((history x).map lines) l (learned x) := by
  obtain ⟨h₁,h₂⟩ := rows x
  obtain ⟨l,s,tr,hc⟩ := realize_rows _ birth_valid h₁
  rw [h₂] at hc
  obtain ⟨he,hm,hf,hn⟩ := ninth x
  obtain ⟨o,t,hs,done,hb⟩ := realize_row hc he
  rw [hn] at done
  rw [bits,hm,hf] at hb
  have ht : t = learned x := by
    rw [learned,← done.proj]
    exact Trio.ext (hs.up.after_spike (congrArg Trio.U hb))
      (hs.side.after_spike (congrArg Trio.V hb))
      (hs.output.after_spike (congrArg Trio.R hb))
  subst t
  rw [history,List.map_append]
  exact ⟨_,tr.append (.cons hs (.nil _))⟩

def start := duplicate birth
def memory (x : Bool) := duplicate (learned x)
def training (x : Bool) := ((history x).map lines).map duplicate

theorem train (x : Bool) : ∃ l, Trace Trial start (training x) l (memory x) := by
  obtain ⟨l,h⟩ := learn_copy x
  exact ⟨_,duplicate_trace h⟩

theorem same_training : (training false).Perm (training true) :=
  (same_lessons.map lines).map duplicate

end HiddenAction
