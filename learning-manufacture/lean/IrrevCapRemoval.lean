import IrrevCapTheta

/-!
# Removing small regions with few outgoing edges

Opening paragraph of the section "Removing small regions with few outgoing edges" of
`capacity.tex` (PR 126). Fix `a`, `G` and `k`. As long as possible remove a nonempty set `F` of
size at most `k` with fewer than `a|F|` edges to the rest of the current graph; `S` is the
remainder. Then `|S| ≤ n s_{a,k}(G)` by (4), and at most `a n` edges join different parts.

* `RemovalStep G a k H F`: one removal step from the current vertex set `H`.
* `RemovalReachable G a k H`: `H` is obtained from `V` by a finite sequence of removal steps
  `F₁, …, F_j` (in removal order).
* `locallyExpanding_iff_forall_not_removalStep`: no further step is possible exactly when the
  remainder satisfies the constraint of (4).
* `exists_removal_terminal`: the process terminates (for every `a`, `k`).
* `RemovalReachable.removal_partition`: **the removal argument.** For any terminal remainder `S`,
  `|S| ≤ n s_{a,k}(G)`, and the partition of `V` into `S` and the removed sets (encoded by a
  labelling `f : V → V`; `S` is one part, the other parts have at most `k` sites) has at most
  `a (n - |S|) ≤ a n` crossing edges.
* `RemovalReachable.isolate`: the variant used for the geometric zero set, where the sites of the
  remainder are isolated: an admissible partition into parts of size at most `k` with at most
  `a(n - |S|) + D|S|/2` crossing edges.

The proofs reuse the peeling invariant of `IrrevPeelCut` (`Peel.PeelInvariant`, whose threshold
`a|S|/2` becomes `a|F|` after replacing `a` by `2a`).
-/

namespace Irrev
namespace Cap

open Finset
open Irrev.Peel (edgesBetween crossingEdges Admissible PeelInvariant peelWeight)

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- One removal step: `F` is a nonempty subset of the current vertex set `H`, of size at most `k`,
with fewer than `a|F|` edges to the rest `H \ F` of the current graph. -/
def RemovalStep (a : ℝ) (k : ℕ) (H F : Finset V) : Prop :=
  F ⊆ H ∧ F.Nonempty ∧ #F ≤ k ∧ (edgesBetween G F (H \ F) : ℝ) < a * #F

/-- The vertex sets reachable from `V` by a finite sequence of removal steps. -/
inductive RemovalReachable (a : ℝ) (k : ℕ) : Finset V → Prop
  | start : RemovalReachable a k univ
  | step {H F : Finset V} : RemovalReachable a k H → RemovalStep G a k H F →
      RemovalReachable a k (H \ F)

variable {G}

omit [Fintype V] in
/-- The process stops exactly when the remainder satisfies the constraint of (4). -/
theorem locallyExpanding_iff_forall_not_removalStep {a : ℝ} {k : ℕ} {H : Finset V} :
    LocallyExpanding G a k H ↔ ∀ F, ¬ RemovalStep G a k H F := by
  constructor
  · rintro h F ⟨hF, hne, hFk, hlt⟩
    exact absurd (h F hF (card_pos.2 hne) hFk) (not_le.2 hlt)
  · intro h F hF h1 hFk
    by_contra hlt
    exact h F ⟨hF, card_pos.1 h1, hFk, not_le.1 hlt⟩

/-- The removal process terminates: some reachable remainder admits no further step. -/
theorem exists_removal_terminal (a : ℝ) (k : ℕ) :
    ∃ H : Finset V, RemovalReachable G a k H ∧ LocallyExpanding G a k H := by
  suffices h : ∀ m, ∀ H : Finset V, #H = m → RemovalReachable G a k H →
      ∃ H' : Finset V, RemovalReachable G a k H' ∧ LocallyExpanding G a k H' from
    h _ univ rfl RemovalReachable.start
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro H hm hH
    by_cases hst : LocallyExpanding G a k H
    · exact ⟨H, hH, hst⟩
    · rw [locallyExpanding_iff_forall_not_removalStep] at hst
      push Not at hst
      obtain ⟨F, hF⟩ := hst
      exact ih #(H \ F) (hm ▸ card_lt_card (sdiff_ssubset hF.1 hF.2.1)) _ rfl (hH.step hF)

/-- Removal steps preserve the peeling invariant of `IrrevPeelCut` with threshold `2a`. -/
theorem RemovalReachable.peelInvariant {a : ℝ} {k : ℕ} (hk : 1 ≤ k) {H : Finset V}
    (h : RemovalReachable G a k H) : PeelInvariant G k (2 * a) H := by
  induction h with
  | start => exact Peel.peelInvariant_univ hk _
  | step _ hstep ih =>
    obtain ⟨hF, hne, hFk, hlt⟩ := hstep
    exact ih.step hF hne hFk (by linarith)

/-- Ordered crossing pairs of `G` for a labelling `f`, split along `H × H`. -/
theorem card_crossing_pairs_split (f : V → V) (H : Finset V) :
    #((univ ×ˢ univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2 ∧ f p.1 ≠ f p.2)) =
      #((univ ×ˢ univ : Finset (V × V)).filter
        (fun p => G.Adj p.1 p.2 ∧ f p.1 ≠ f p.2 ∧ (p.1 ∈ H ∧ p.2 ∈ H))) + peelWeight G f H := by
  unfold peelWeight
  rw [← card_filter_add_card_filter_not (p := fun p : V × V => p.1 ∈ H ∧ p.2 ∈ H), filter_filter,
    filter_filter]
  simp only [and_assoc]

/-- **The removal argument.** Let `S` be a remainder of the removal process (threshold `a|F|`,
sets of size at most `k`) at which no further step is possible. Then `|S| ≤ n s_{a,k}(G)`, and the
partition of `V` into `S` and the removed sets — encoded by a labelling `f`, in which `S` forms one
part and every other part has at most `k` sites — has at most `a (n - |S|)` crossing edges. -/
theorem RemovalReachable.removal_partition {a : ℝ} {k : ℕ} (hk : 1 ≤ k) {S : Finset V}
    (h : RemovalReachable G a k S) (hstop : LocallyExpanding G a k S) :
    (#S : ℝ) ≤ Fintype.card V * sAK G a k ∧
      ∃ f : V → V, (∀ u ∈ S, ∀ w, f w = f u ↔ w ∈ S) ∧
        (∀ v ∉ S, #(univ.filter (fun w => f w = f v)) ≤ k) ∧
        (#(crossingEdges G f) : ℝ) ≤ a * (Fintype.card V - #S) := by
  refine ⟨card_le_mul_sAK hstop, ?_⟩
  obtain ⟨f, hadm, hfS, hfout, hw⟩ := h.peelInvariant hk
  have hcompl : ((#Sᶜ : ℕ) : ℝ) = Fintype.card V - #S := by
    rw [card_compl, Nat.cast_sub (card_le_univ S)]
  rw [← hcompl]
  rcases S.eq_empty_or_nonempty with hS | ⟨c, hc⟩
  · subst hS
    refine ⟨f, fun u hu => absurd hu (notMem_empty u), fun v _ => hadm _, ?_⟩
    have h2 := Peel.two_mul_card_crossingEdges (G := G) f
    have hsplit := card_crossing_pairs_split (G := G) f ∅
    simp only [notMem_empty, and_false, filter_false, card_empty, zero_add] at hsplit
    have : (2 * #(crossingEdges G f) : ℝ) ≤ 2 * a * #(∅ : Finset V)ᶜ := by
      exact_mod_cast (h2.trans hsplit) ▸ hw
    linarith
  · set g : V → V := fun v => if v ∈ S then c else f v with hg
    have hgS : ∀ v ∈ S, g v = c := fun v hv => by simp [hg, hv]
    have hgout : ∀ v ∉ S, g v = f v := fun v hv => by simp [hg, hv]
    have hne : ∀ v ∉ S, f v ≠ c := fun v hv heq => hfout v hv (heq ▸ hc)
    refine ⟨g, ?_, ?_, ?_⟩
    · intro u hu w
      rw [hgS u hu]
      by_cases hw : w ∈ S
      · simp [hgS w hw, hw]
      · simp only [hgout w hw, hw, iff_false]
        exact hne w hw
    · intro v hv
      refine (card_le_card ?_).trans (hadm (f v))
      intro w hw'
      rw [mem_filter] at hw' ⊢
      refine ⟨mem_univ w, ?_⟩
      rw [hgout v hv] at hw'
      by_cases hwS : w ∈ S
      · exact absurd (hgS w hwS ▸ hw'.2).symm (hne v hv)
      · rw [← hgout w hwS]; exact hw'.2
    · have h2 := Peel.two_mul_card_crossingEdges (G := G) g
      have hset : (univ ×ˢ univ : Finset (V × V)).filter
            (fun p => G.Adj p.1 p.2 ∧ g p.1 ≠ g p.2) =
          (univ ×ˢ univ : Finset (V × V)).filter
            (fun p => G.Adj p.1 p.2 ∧ f p.1 ≠ f p.2 ∧ ¬ (p.1 ∈ S ∧ p.2 ∈ S)) := by
        ext ⟨u, w⟩
        simp only [mem_filter, mem_product, mem_univ, true_and]
        by_cases hu : u ∈ S <;> by_cases hw : w ∈ S
        · simp [hgS u hu, hgS w hw, hu, hw]
        · rw [hgS u hu, hgout w hw, hfS u hu]
          have h1 : c ≠ f w := (hne w hw).symm
          have h2 : u ≠ f w := fun heq => hfout w hw (heq ▸ hu)
          simp [h1, h2, hw]
        · rw [hgout u hu, hgS w hw, hfS w hw]
          have h1 : f u ≠ c := hne u hu
          have h2 : f u ≠ w := fun heq => hfout u hu (heq ▸ hw)
          simp [h1, h2, hu]
        · simp [hgout u hu, hgout w hw, hu]
      rw [hset] at h2
      have : (2 * #(crossingEdges G g) : ℝ) ≤ 2 * a * #Sᶜ := by
        have h2' : (2 * #(crossingEdges G g) : ℝ) = peelWeight G f S := by
          unfold peelWeight; exact_mod_cast h2
        rw [h2']; exact hw
      linarith

/-- The removal argument with the bound `a n` of the paper (for `a ≥ 0`), starting from the
existence of a terminal remainder. -/
theorem exists_removal_partition {a : ℝ} {k : ℕ} (hk : 1 ≤ k) (ha : 0 ≤ a) :
    ∃ S : Finset V, RemovalReachable G a k S ∧ LocallyExpanding G a k S ∧
      (#S : ℝ) ≤ Fintype.card V * sAK G a k ∧
      ∃ f : V → V, (∀ u ∈ S, ∀ w, f w = f u ↔ w ∈ S) ∧
        (∀ v ∉ S, #(univ.filter (fun w => f w = f v)) ≤ k) ∧
        (#(crossingEdges G f) : ℝ) ≤ a * Fintype.card V := by
  obtain ⟨S, hS, hstop⟩ := exists_removal_terminal (G := G) a k
  obtain ⟨hcard, f, h1, h2, h3⟩ := hS.removal_partition hk hstop
  refine ⟨S, hS, hstop, hcard, f, h1, h2, h3.trans ?_⟩
  have : (0 : ℝ) ≤ #S := Nat.cast_nonneg _
  nlinarith

/-- The remainder isolated: the removed parts together with the singletons of the remainder `S`
form a partition into parts of size at most `k` with at most `a(n - |S|) + D|S|/2` crossing edges
(the paper's "isolate the remainder at cost at most `D|S|` extra edges"). -/
theorem RemovalReachable.isolate {a : ℝ} {k D : ℕ} (hk : 1 ≤ k) (hD : ∀ v, G.degree v ≤ D)
    {S : Finset V} (h : RemovalReachable G a k S) :
    ∃ f : V → V, Admissible k f ∧
      2 * (#(crossingEdges G f) : ℝ) ≤ 2 * a * (Fintype.card V - #S) + D * #S := by
  obtain ⟨f, hadm, hfS, -, hw⟩ := h.peelInvariant hk
  refine ⟨f, hadm, ?_⟩
  have hcompl : ((#Sᶜ : ℕ) : ℝ) = Fintype.card V - #S := by
    rw [card_compl, Nat.cast_sub (card_le_univ S)]
  rw [← hcompl]
  have h2 := Peel.two_mul_card_crossingEdges (G := G) f
  have hsplit := card_crossing_pairs_split (G := G) f S
  have hin : #((univ ×ˢ univ : Finset (V × V)).filter
      (fun p => G.Adj p.1 p.2 ∧ f p.1 ≠ f p.2 ∧ (p.1 ∈ S ∧ p.2 ∈ S))) ≤ edgesBetween G S S := by
    apply card_le_card
    rintro ⟨u, w⟩ hp
    simp only [mem_filter, mem_product, mem_univ, true_and] at hp ⊢
    exact ⟨hp.2.2, hp.1⟩
  have hSS := Peel.edgesBetween_le hD S S
  have h2R : (2 * #(crossingEdges G f) : ℝ) ≤ D * #S + peelWeight G f S := by
    have : 2 * #(crossingEdges G f) ≤ D * #S + peelWeight G f S := by omega
    exact_mod_cast this
  linarith

end Cap
end Irrev
