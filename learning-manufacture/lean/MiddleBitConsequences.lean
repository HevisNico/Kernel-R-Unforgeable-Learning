module

public import MiddleBitRestriction

/-! Counting just the internal nodes, and the one-way communication
consequence for the partition furnished by the row theorem. -/
@[expose] public section
noncomputable section
namespace MiddleBit
open Finset
open scoped Classical

variable {n : ℕ} {π : Order n} {Node : Type}

def internal [Fintype Node] (D : OBDD π Node) :=
  univ.filter (fun s => D.query s ≠ none)

private theorem terminal (D : OBDD π Node) (s : Node) (h : D.query s = none) (x : Bits n) :
    D.eval s x = D.output s := by
  rw [OBDD.eval]
  split <;> grind

/-- All terminal nodes can be represented by the two constant functions. -/
theorem internal_nodes [Fintype Node] (hn : 1 ≤ n) (D : OBDD π Node)
    (hd : D.Computes (n-1)) : 2^n ≤ ((internal D).card + 2) * 2^6638 := by
  obtain ⟨k,_,hk⟩ := middle_bit_rows hn π
  let g : (↥(internal D) ⊕ Bool) → Pair → Prop
    | .inl s => fun b => D.eval s.val (bits n b)
    | .inr c => fun _ => c = true
  have hc : (rows n (left π k) (right π k)).card ≤ Fintype.card (↥(internal D) ⊕ Bool) := by
    apply row_transfer g
    intro z hz
    obtain ⟨a,ha⟩ := D.reaches D.root k (bits n z)
    have he (b : Pair) : row n (left π k) (right π k) z b = D.eval a (bits n b) := by
      change high (product n (combined π k z b)) = _
      rw [high_iff hn,← hd _ (combined_mem π k hz b),combined_bits]
      exact ha _
    by_cases h : D.query a = none
    · refine ⟨.inr (decide (D.output a)),fun b => ?_⟩
      rw [he,terminal D a h]
      simp [g]
    exact ⟨.inl ⟨a,mem_filter.mpr ⟨mem_univ _,h⟩⟩,he⟩
  rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_bool] at hc
  exact hk.trans (Nat.mul_le_mul_right _ hc)

private theorem remove_loss {k M : ℕ} (h : 2^n ≤ M*2^k) (hp : 0 < M) :
    2^(n-k) ≤ M := by
  by_cases hk : k ≤ n
  · apply le_of_mul_le_mul_right _ (show 0 < (2:ℕ)^k by positivity)
    rw [← pow_add,Nat.sub_add_cancel hk]
    exact h
  rw [Nat.sub_eq_zero_of_le (by omega),pow_zero]
  exact hp

/-- Equivalent natural-exponent version, including short words. -/
theorem middle_bit_rows_nat (hn : 1 ≤ n) (π : Order n) :
    ∃ h ≤ 2*n, 2^(n-6638) ≤ (rows n (left π h) (right π h)).card := by
  obtain ⟨h,hh,he⟩ := middle_bit_rows hn π
  refine ⟨h,hh,remove_loss he ?_⟩
  exact (((powerset_nonempty _).product (powerset_nonempty _)).image _).card_pos

/-- For the chosen prefix any exact fixed-length one-way message needs
at least n-6638 bits. Even allowing the encoder to see the whole row
index and the decoder to see a redundant full completion is harmless. -/
theorem one_way (hn : 1 ≤ n) (π : Order n) :
    ∃ h ≤ 2*n, ∀ (k : ℕ) (send : Pair → Fin k → Bool)
      (receive : (Fin k → Bool) → Pair → Prop),
      (∀ z ∈ space n, ∀ b : Pair,
        receive (send z) b ↔ productBit (n-1) (combined π h z b)) → n-6638 ≤ k := by
  obtain ⟨h,hh,he⟩ := middle_bit_rows_nat hn π
  refine ⟨h,hh,fun k send receive hc => ?_⟩
  have hb : (rows n (left π h) (right π h)).card ≤ Fintype.card (Fin k → Bool) := by
    apply row_transfer receive
    intro z hz
    refine ⟨send z,fun b => ?_⟩
    change high (product n (combined π h z b)) = _
    rw [high_iff hn,hc z hz b]
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at hb
  exact le_of_not_gt fun hgt => (he.trans hb).not_gt (Nat.pow_lt_pow_right (by decide) hgt)

end MiddleBit
