module

public import AndreevMachineFold

/-! # Uniform circuit synthesis for indexed finite tests -/

@[expose] public section
namespace Andreev.Machine.Builder
open BitProgram BitProgram.Gates BitProgram.Clauses

def restoreGates (k : ℕ) (l : List Gate) :=
  List.ofFn fun i : Fin k => read l (k-1-i.val) (ref,ref)

theorem restoreGates_eq (l : List Gate) : restoreGates l.length l = l.reverse := by
  apply List.ext_getElem (by simp [restoreGates])
  intro i h hi
  rw [List.getElem_reverse]
  simp only [restoreGates,List.getElem_ofFn,BitProgram.read]
  rw [List.getElem?_eq_getElem (by rw [List.length_reverse] at hi; omega)]
  rfl

def finish (z : ℕ × Acc) : Input :=
  let k := z.2.1.1 - z.1
  ((z.1,k,restoreGates k z.2.1.2),z.2.2)

open Fast in
theorem fast_finish : Fast finish := by
  have v : Fast (fun x : ℕ × Acc => x.2.1.1) := fst.comp (fst.comp snd)
  have k := v.sub fst
  have l : Fast (fun x : ℕ × Acc => x.2.1.2) := snd.comp (fst.comp snd)
  have r := k.table ((l.comp fst).get (((k.comp fst).sub (constNat 1)).sub snd)
    (fast_ref.pair fast_ref))
  exact (fst.pair (k.pair r)).pair (snd.comp snd)

theorem finished {n : ℕ} (s : Stage n) (p : Literal) {P : Bits n → Prop} (hp : s.Has p P) :
    ∃ c : Circuit n s.v, finish (n,s.data,p) = Gates.encode c ∧
      ∀ b, c.Accept b ↔ P b := by
  obtain ⟨l,rfl,h⟩ := hp
  refine ⟨⟨s.net,l⟩,?_,h⟩
  have k : s.v-n = (gates s.net).reverse.length := by
    rw [List.length_reverse]
    have := Gates.size s.net
    omega
  simp only [finish,Stage.data,Gates.encode,k,restoreGates_eq,List.reverse_reverse]

theorem synthesize {n m : Message → ℕ} {L : Test n} (hn : Fast n) (hm : Fast m)
    (h : Builds n m L) :
    ∃ f : Message → Input, Fast f ∧ ∀ x, ∃ v, ∃ c : Circuit (n x) v,
      f x = Gates.encode c ∧ ∀ b, c.Accept b ↔ ∀ j < m x, L x j b := by
  obtain ⟨g,d,hg,ok⟩ := h.loop
  have u := ok.fast hn hm hg rfl
  refine ⟨_,fast_finish.comp (hn.pair u),fun x => ?_⟩
  obtain ⟨s,p,e,_,hp⟩ := ok x (m x) le_rfl
  refine ⟨s.v,?_⟩
  rw [e]
  exact finished s p hp

end Andreev.Machine.Builder
