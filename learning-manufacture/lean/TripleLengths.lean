module

public import TripleCover

/-! Exact lengths by combining sheets of coprime sizes. The number of
copies comes from a modular inverse with an explicit formula. -/
@[expose] public section
namespace GrowingDegree.Triple.Family
open Cover Sheets

def scale (q : ℕ) := Nat.log 2 q / 16
def count (q : ℕ) := 4 * scale q
def blocks (q : ℕ) :=
  q * ((3^count q + 1)/2)^count q % 3^count q
def tailBlocks (q : ℕ) := (q-blocks q*2^count q)/3^count q

theorem inverse (k : ℕ) :
    ((3^k+1)/2)^k * 2^k ≡ 1 [MOD 3^k] := by
  have g : (3^k+1)/2 * 2 = 3^k+1 := by
    obtain ⟨x,hx⟩ := (show Odd (3:ℕ) by decide).pow (n := k)
    omega
  rw [← mul_pow,g]
  have h : 3^k+1 ≡ 1 [MOD 3^k] := by
    rw [Nat.ModEq, Nat.add_mod, Nat.mod_self,zero_add,Nat.mod_mod]
  simpa only [one_pow] using h.pow k

theorem fits (q : ℕ) : blocks q * 2^count q ≤ q := by
  by_cases h : q = 0
  · simp [blocks,h]
  have b := Nat.mod_lt (q*((3^count q+1)/2)^count q)
    (by positivity : 0 < 3^count q)
  refine (Nat.mul_le_mul_right (2^count q) b.le).trans ?_
  rw [← mul_pow]
  calc
    _ ≤ (2^4)^count q := Nat.pow_le_pow_left (by decide) _
    _ ≤ 2^Nat.log 2 q := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by unfold count scale; omega)
    _ ≤ q := Nat.pow_log_le_self _ h

theorem lengths (q : ℕ) : blocks q * 2^count q + tailBlocks q * 3^count q = q := by
  have h : blocks q * 2^count q ≡ q [MOD 3^count q] := by
    unfold blocks
    refine ((Nat.mod_modEq _ _).mul_right _).trans ?_
    rw [Nat.mul_assoc]
    simpa using (inverse (count q)).mul_left q
  have t := (Nat.modEq_iff_dvd' (fits q)).mp h
  rw [tailBlocks,Nat.div_mul_cancel t,Nat.add_sub_of_le (fits q)]

abbrev Space (q : ℕ) :=
  (Fin (blocks q) × Digits.State 2 (scale q)) ⊕
  (Fin (tailBlocks q) × Digits.State 3 (scale q))

def index (q : ℕ) : Space q ≃ Fin q :=
  ((Equiv.sumCongr
    ((Equiv.prodCongr (Equiv.refl _) (Digits.index 2 (scale q))).trans finProdFinEquiv)
    ((Equiv.prodCongr (Equiv.refl _) (Digits.index 3 (scale q))).trans finProdFinEquiv)).trans
    finSumFinEquiv).trans (finCongr (lengths q))

def system (q : ℕ) : Sheets (Space q) :=
  join (copies (Digits.sheets 2 (scale q) (.inl rfl)) (blocks q))
    (copies (Digits.sheets 3 (scale q) (.inr rfl)) (tailBlocks q))

def host (q : ℕ) : Host (3*q) (4*q) := Sheets.host (index q) (system q)

theorem regular (q : ℕ) : Regular (host q) := Sheets.regular _ _

theorem clean {q R : ℕ} (room : 25*(2*(R+1)+1+1) < scale q) (j : Fin (4*q)) :
    Clean (host q) j R := by
  have g : 2*Chart.radius (2*(R+1)+1+1) < 2*(2:ℤ)^scale q := by
    rw [Chart.radius,← pow_mul]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by decide) room) (by decide)
  exact Sheets.clean (index q) (system q)
    (((Digits.good (.inl rfl) g).copies _).join ((Digits.good (.inr rfl) g).copies _)) j

end GrowingDegree.Triple.Family
