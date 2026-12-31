import MemoryProbeParityChain
import MemoryProbeParityMajority
import Mathlib.Logic.Equiv.Fin.Rotate

/-! # A reader from the actual edge letters

For each scored site normalize its own relative bit to false. The D letters
then have a unique compatible assignment on the entire chain. This permits
alignment of every B letter without knowing any latent bit. The reader can
ignore pins and the B letters of the bridges.
-/

noncomputable section

namespace MemoryProbe.Parity.Chain

open Finset

variable {l n : ℕ}

abbrev Edge (l n : ℕ) := Site l n ⊕ Fin n

variable (p : Ports l)

/-- Cycle edges are indexed by their starting position in cyclic order.
The remaining indices are the n bridges. -/
def start : Edge l n → Site l n
  | .inl u => u
  | .inr i => (i.castSucc, p.right i.val)

def finish : Edge l n → Site l n
  | .inl u => (u.1, finRotate l u.2)
  | .inr i => (i.succ, p.left (i.val + 1))

theorem edge_adj (hl : 3 ≤ l) (e : Edge l n) :
    (graph p n).Adj (start p e) (finish p e) := by
  cases e with
  | inr i => exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  | inl v =>
    refine Or.inl ⟨rfl, ?_⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hl
    rw [Nat.add_comm] at hm
    subst l
    rw [SimpleGraph.cycleGraph_adj]
    exact Or.inr (by simp [start, finish])

/-- An orientation flag is chosen independently on every edge. -/
def src (rev : Edge l n → Bool) (e : Edge l n) :=
  if rev e then finish p e else start p e

def dst (rev : Edge l n → Bool) (e : Edge l n) :=
  if rev e then start p e else finish p e

def word (rev : Edge l n → Bool) (x : Site l n → State)
    (z : Fin (n+1) → Fin l → Bool) (b : Fin n → Bool) (e : Edge l n) : State :=
  report (x (src p rev e)) (x (dst p rev e))
    (Sum.elim (fun u ↦ z u.1 u.2) b e)

/-- Compatibility of first bits with the observed D coordinates. -/
def Fits (w : Edge l n → State) (g : Site l n → Bool) : Prop :=
  ∀ e, (g (start p e) ^^ g (finish p e)) = (w e).1

private theorem fixed_cycle (f : Fin l → Bool) (hf : ∀ i, f i = f (finRotate l i))
    (i j : Fin l) : f i = f j := by
  cases l with
  | zero => exact Fin.elim0 i
  | succ m =>
    have h (u : Fin (m + 1)) : f u = f 0 := by
      induction u using Fin.induction with
      | zero => rfl
      | succ a ih =>
        have hs : finRotate (m + 1) a.castSucc = a.succ := finRotate_of_lt a.isLt
        rw [← hs, ← hf]
        exact ih
    exact (h i).trans (h j).symm

/-- Connectivity in the form needed for the D letters. -/
theorem fixed_chain (f : Site l n → Bool)
    (hf : ∀ e, f (start p e) = f (finish p e)) (u v : Site l n) : f u = f v := by
  have hc (i : Fin (n + 1)) (a b : Fin l) : f (i,a) = f (i,b) :=
    fixed_cycle (fun j ↦ f (i,j)) (fun j ↦ hf (.inl (i,j))) a b
  have h (i : Fin (n + 1)) : ∀ j, f (i,j) = f (0, p.left 0) := by
    induction i using Fin.induction with
    | zero => exact fun j ↦ hc 0 j _
    | succ i ih =>
      intro j
      exact (hc i.succ j (p.left (i.val + 1))).trans
        ((hf (.inr i)).symm.trans (ih _))
  exact (h _ _).trans (h _ _).symm

private theorem xor_swap : ∀ a b c d : Bool, (a ^^ b) = (c ^^ d) →
    (a ^^ c) = (b ^^ d) := by decide

theorem unique_fit {w : Edge l n → State} {g h : Site l n → Bool}
    (hg : Fits p w g) (hh : Fits p w h) (v : Site l n) (hv : g v = h v) : g = h := by
  funext u
  have he := fixed_chain p (fun i ↦ g i ^^ h i)
    (fun e ↦ xor_swap _ _ _ _ ((hg e).trans (hh e).symm)) u v
  simpa [hv] using he

/-- This selection depends only on the observed word and the scored vertex.
Its fallback value covers inconsistent words. -/
def recover (v : Site l n) (w : Edge l n → State) : Site l n → Bool := by
  classical
  exact if h : ∃ g, Fits p w g ∧ g v = false then Classical.choose h else fun _ ↦ false

theorem recover_word (v : Site l n) (rev : Edge l n → Bool) (x : Site l n → State)
    (z : Fin (n+1) → Fin l → Bool) (b : Fin n → Bool) :
    recover p v (word p rev x z b) = fun u ↦ (x u).1 ^^ (x v).1 := by
  let g := fun u ↦ (x u).1 ^^ (x v).1
  have hg : Fits p (word p rev x z b) g := by
    intro e
    unfold g word report src dst
    cases rev e <;> simp [Bool.xor_comm, Bool.xor_left_comm]
  have hv : g v = false := by simp [g]
  have h : ∃ g, Fits p (word p rev x z b) g ∧ g v = false := ⟨g, hg, hv⟩
  rw [recover, dite_eq_left h]
  exact unique_fit p (Classical.choose_spec h).1 hg v ((Classical.choose_spec h).2.trans hv.symm)

/-- Site prediction based only on the noisy edge letters and the known graph. -/
def readBit (v : Site l n) (rev : Edge l n → Bool) (w : Edge l n → State) : Bool :=
  majority fun j ↦ ∏ i : Fin l,
    sgn (w (.inl (j,i))).2 * sgn (recover p v w (src p rev (.inl (j,i))))

/-- Arbitrary orientations and arbitrary bridge noises. For odd cycles the
reader's vote is the site bit times the independent cycle noise products. -/
theorem readBit_eq (hl : Odd l) (v : Site l n) (rev : Edge l n → Bool)
    (x : Site l n → State) (z : Fin (n+1) → Fin l → Bool) (b : Fin n → Bool) :
    readBit p v rev (word p rev x z b) =
      majority (fun j ↦ sgn (x v).1 * parity (z j)) := by
  unfold readBit
  rw [recover_word]
  refine Eq.trans ?_ (majority_eq hl (fun _ ↦ finRotate l) (fun j i ↦ x (j,i))
    (x v).1 (fun j i ↦ rev (.inl (j,i))) z)
  congr 1
  funext j
  apply prod_congr rfl
  intro i _
  unfold aligned word src dst
  cases rev (.inl (j, i)) <;> rfl

/-- Unordered edge indexing for the comparison with the cut budget. -/
def edgePair (e : Edge l n) : Sym2 (Site l n) := s(start p e, finish p e)

private theorem rotate_twice (hl : 3 ≤ l) (i : Fin l) :
    finRotate l (finRotate l i) ≠ i := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hl
  rw [Nat.add_comm] at hm
  subst l
  simp only [finRotate_apply, add_assoc, ne_eq, add_eq_left]
  exact ne_of_beq_false rfl

theorem edge_injective (hl : 3 ≤ l) : Function.Injective (edgePair (n := n) p) := by
  intro e f h
  rw [edgePair, edgePair, Sym2.eq_iff] at h
  cases e with
  | inl u =>
    cases f with
    | inl v =>
      rcases h with ⟨h, _⟩ | ⟨h, h'⟩
      · exact congrArg Sum.inl h
      · have ha : u.2 = finRotate l v.2 := congrArg Prod.snd h
        have hb : finRotate l u.2 = v.2 := congrArg Prod.snd h'
        exact (rotate_twice hl u.2 (by rw [hb, ← ha])).elim
    | inr j =>
      simp only [start, finish, Prod.ext_iff, Fin.ext_iff,
        Fin.val_castSucc, Fin.val_succ] at h
      omega
  | inr i =>
    cases f with
    | inl v =>
      simp only [start, finish, Prod.ext_iff, Fin.ext_iff,
        Fin.val_castSucc, Fin.val_succ] at h
      omega
    | inr j =>
      simp only [start, finish, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h
      exact congrArg Sum.inr (Fin.ext (by omega))

private theorem exists_bridge {u v : Site l n} (h : bridge p u v) :
    ∃ e, edgePair p e = s(u,v) := by
  have hi : u.1.val < n := by have := h.1; omega
  let i : Fin n := ⟨u.1.val, hi⟩
  have ha : start p (.inr i) = u := Prod.ext (Fin.ext rfl) h.2.1.symm
  have hb : finish p (.inr i) = v := Prod.ext (Fin.ext h.1) (by
    change p.left (u.1.val + 1) = v.2
    rw [h.1, h.2.2])
  exact ⟨.inr i, by rw [edgePair, ha, hb]⟩

theorem edge_surjective (hl : 3 ≤ l) {u v : Site l n} (h : (graph p n).Adj u v) :
    ∃ e, edgePair p e = s(u,v) := by
  rcases h with ⟨he, ha⟩ | h | h
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hl
    rw [Nat.add_comm] at hm
    subst l
    rcases SimpleGraph.cycleGraph_adj.mp ha with h | h
    · have hh : finish p (.inl v) = u :=
        Prod.ext he.symm (by simpa [finish] using (sub_eq_iff_eq_add'.mp h).symm)
      exact ⟨.inl v, by rw [edgePair, hh, Sym2.eq_swap]; rfl⟩
    · have hh : finish p (.inl u) = v :=
        Prod.ext he (by simpa [finish] using (sub_eq_iff_eq_add'.mp h).symm)
      exact ⟨.inl u, by rw [edgePair, hh]; rfl⟩
  · exact exists_bridge p h
  · rw [Sym2.eq_swap]
    exact exists_bridge p h

end MemoryProbe.Parity.Chain
