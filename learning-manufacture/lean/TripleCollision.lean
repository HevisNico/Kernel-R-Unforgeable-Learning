module

public import TripleCounting

/-! Switch one of two reachable endpoints of a deleted row. In the
resulting configuration both slots are in a small set near the root. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.Triple.Config
open scoped Classical BigOperators
open TriSum (flag flag_prob)

variable {n m R : ℕ} {c : Config n m} {s t : Slot m} {j : Fin m}

theorem preserve (h : c.Apart s t) (ne : s.1 ≠ j) (far : t ∉ c.zone j R)
    {r : ℕ} {v} (le : r ≤ R) (u : Near c.H j {s.1} r v) :
    Near (flip h).H j ∅ r v := by
  have jt : j ≠ t.1 := by
    intro e
    exact c.outside far 0 (by rw [← e]; exact .root 0)
  have same (k) (a : k ≠ s.1) (b : k ≠ t.1) : (flip h).H k = c.H k :=
    Function.Embedding.ext (c.same a b)
  rcases u.erase t.1 with g|⟨d,i,lt,hit⟩
  · have eq (k) (f : k ∉ insert t.1 ({s.1} : Finset _)) : (flip h).H k = c.H k :=
      same k (fun e => f (by simp [e])) (fun e => f (by simp [e]))
    exact (g.change (same _ ne.symm jt) eq).extend (Finset.empty_subset _) le_rfl
  exact (c.outside far i (hit.extend (Finset.empty_subset _) (by omega))).elim

def Witness (c : Config n m) (j : Fin m) (R : ℕ) (s : Slot m) :=
  s.1 ≠ j ∧ Near c.H j {s.1} (R+1) (c.H s.1 s.2) ∧
  ∃ a, a ≠ s.2 ∧ Near c.H j {s.1} R (c.H s.1 a)

theorem witness (bad : ¬ Clean c.H j R) : ∃ s, Witness c j R s := by
  unfold Clean at bad
  push Not at bad
  obtain ⟨k,ne,a,b,ha,hb,diff⟩ := bad
  exact ⟨(k,a),ne,ha,b,Ne.symm diff,hb⟩

def width (r : ℕ) := 36 * 12^(r+1)

theorem collision (j : Fin m) (hn : 0 < n) (room : 432 + width R + n ≤ m*3) :
    (𝔼 c : Config n m, flag (¬ Clean c.H j R)) ≤ (↑(width R ^ 2) : ℝ) / n := by
  have pick (c : Config n m) : ∃ s, ¬ Clean c.H j R → Witness c j R s := by
    by_cases b : Clean c.H j R
    · exact ⟨(j,0),fun e => (e b).elim⟩
    obtain ⟨s,h⟩ := witness b
    exact ⟨s,fun _ => h⟩
  choose first good using pick
  have ub (P : Config n m → Prop) : (𝔼 c, flag (P c)) ≤ 1 := by
    rw [flag_prob]
    exact div_le_one_of_le₀ (by exact_mod_cast Fintype.card_subtype_le _) (by positivity)
  refine le_trans ?_ (mul_le_of_le_one_left (by positivity) (ub (fun _ => True)))
  apply expect_ratio hn
  refine count_switch _ _ first (fun c => c.zone (first c).1 1 ∪ c.zone j (R+1))
    (fun c => c.zone j (R+1) ×ˢ c.zone j (R+1)) _ ?_ ?_ ?_
  · intro c _
    have a := c.zone_size (first c).1 1
    have b := c.zone_size j (R+1)
    have d := Finset.card_union_le (c.zone (first c).1 1) (c.zone j (R+1))
    unfold width at room
    omega
  · intro c
    rw [Finset.card_product,sq]
    exact Nat.mul_le_mul (c.zone_size j _) (c.zone_size j _)
  intro c bad t ht
  have g := not_or.mp (mt Finset.mem_union.mpr ht)
  have h := c.apart g.1
  obtain ⟨ne,u,a,diff,v⟩ := good c bad
  refine ⟨h,trivial,Finset.mem_product.mpr ⟨?_,?_⟩⟩
  · refine Finset.mem_product.mpr ⟨((flip h).mem_rows).mpr ⟨a,((flip h).mem_ball).mpr ?_⟩,
      Finset.mem_univ _⟩
    rw [show (flip h).H (first c).1 a = _ from h.fixed diff]
    exact preserve h ne g.2 le_rfl (v.extend (by rfl) (by omega))
  · refine Finset.mem_product.mpr ⟨((flip h).mem_rows).mpr ⟨t.2,((flip h).mem_ball).mpr ?_⟩,
      Finset.mem_univ _⟩
    change Near _ _ _ _ (c.val (first c) t t.1 t.2)
    rw [c.rev,c.moved]
    exact preserve h ne g.2 le_rfl u

end GrowingDegree.Triple.Config
