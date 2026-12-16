module

public import AndreevMachineLogic

/-! # Conjoining a polynomial number of local constraints -/

@[expose] public section
namespace Andreev.Machine.Builder
open BitProgram BitProgram.Gates BitProgram.Clauses Families

def beginAcc (n : Message → ℕ) (x : Message) : Acc := ((n x,[]),(0,true))

def update (f : Addr × Data → Acc) (z : Message × ℕ × Acc) : Acc :=
  let u := f ((z.1,z.2.1),z.2.2.1)
  both u.1 z.2.2.2 u.2

open Fast in
theorem fast_update {f : Addr × Data → Acc} (h : Fast f) : Fast (update f) := by
  have a : Fast (fun z : Message × ℕ × Acc => z.2.2) := snd.comp snd
  have u := h.comp ((fst.pair (fst.comp snd)).pair (fst.comp a))
  exact fast_both.comp ((fst.comp u).pair ((snd.comp a).pair (snd.comp u)))

def Fold (n m : Message → ℕ) (L : Test n) (u : Message → ℕ → Acc) (d : ℕ) : Prop :=
  ∀ x i, i ≤ m x → ∃ s : Stage (n x), ∃ p : Literal,
    u x i = (s.data,p) ∧ s.v ≤ n x + d*i ∧ s.Has p (fun b => ∀ j < i, L x j b)

variable {n m : Message → ℕ} {L : Test n} {u : Message → ℕ → Acc} {d : ℕ}

theorem Builds.loop (h : Builds n m L) :
    ∃ (f : Addr × Data → Acc) (c : ℕ), Fast f ∧ Fold n m L
      (state (beginAcc n) (update f)) c := by
  obtain ⟨f,c,hf,ok⟩ := h
  refine ⟨f,c+1,hf,?_⟩
  intro x i hi
  induction i with
  | zero =>
    refine ⟨init (n x),(0,true),rfl,by simp [init],?_⟩
    simpa using flag (init (n x)) true
  | succ i ih =>
    obtain ⟨s,p,e,le,hp⟩ := ih (by omega)
    obtain ⟨t,q,eq,sz,ext,hq⟩ := ok x i hi s
    obtain ⟨v,r,ev,sz',hr⟩ := conj (ext _ _ hp) hq
    refine ⟨v,r,?_,by rw [Nat.mul_succ]; omega,?_⟩
    · simp only [state,e,update,eq,ev]
    · simpa only [Nat.forall_lt_succ_right] using hr

theorem reverseSize {A : Type} [Width A] (l : List A) : bits l.reverse = bits l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.reverse_cons,append_bits,ih,cons_bits]; omega

theorem space {k : ℕ} (s : Stage k) {p : Literal} {P : Bits k → Prop} (h : s.Has p P) :
    bits (s.data,p) ≤ 8*(s.v+1)^2 := by
  obtain ⟨a,rfl,_⟩ := h
  simp only [Stage.data,pair_bits,nat_bits,reverseSize,bool_bits,literal]
  have := bound a.wire
  nlinarith [gates_size s.net]

theorem Fold.fast (h : Fold n m L u d) (hn : Fast n) (hm : Fast m)
    {f : Addr × Data → Acc} (hf : Fast f) (eq : state (beginAcc n) (update f) = u) :
    Fast (fun x => u x (m x)) := by
  subst u
  have hx := hn
  have hy := hm
  obtain ⟨_,q,_,pq,bq⟩ := hx
  obtain ⟨_,r,_,pr,br⟩ := hy
  have start : Fast (beginAcc n) := (hn.pair Fast.nil).pair (Fast.zero.pair (.constBool true))
  refine Fast.iterate hm start (fast_update hf) _ (fun _ => rfl) (fun _ _ _ => rfl)
    ((((pq.add (pr.scale d)).add (.const 1)).pow 2).scale 8) ?_
  intro x k hk i hi
  obtain ⟨s,p,e,le,hp⟩ := h x i hi
  rw [e]
  apply (space s hp).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have bn := (bq x k hk).2
  have bm := (br x k hk).2
  rw [nat_bits] at bn bm
  have := Nat.mul_le_mul_left d (show i ≤ r k from by omega)
  omega

end Andreev.Machine.Builder
