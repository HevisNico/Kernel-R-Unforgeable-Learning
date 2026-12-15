module

public import MiddleBitRigidity
public import MiddleBitTarget

/-! Parameters and simultaneous tests on one section. -/
@[expose] public section
noncomputable section
namespace MiddleBit
open Finset
open scoped BigOperators Classical

def coarseR (n : ℕ) := n - n/10
def tol (n : ℕ) : ℚ := 1 / 2^(n/10)
def fineR (n t : ℕ) := n-t+128

structure Plan (n : ℕ) where
  L : Word
  S : Word
  T : Word
  large : 2048 ≤ n
  sub : L ⊆ range n
  third : n ≤ 3*L.card
  half : 2*L.card ≤ n
  starts : S ⊆ L
  pins : T ⊆ L
  sc : S.card ≤ 12
  tc : T.card ≤ 24
  control : ∀ c : G n, (∀ i ∈ S, SmallAt c (2^(coarseR n + 2)) i) →
    32 * weight (coef c) L ≤ ↑(2^n : ℕ) ∧
    4 * weight (coef c) (L \ T) ≤ weight (coef c) L

variable {n : ℕ}

theorem plan_exists (hn : 2048 ≤ n) {L : Word} (hl : L ⊆ range n)
    (ht : n ≤ 3*L.card) (hh : 2*L.card ≤ n) : ∃ p : Plan n, p.L = L := by
  let m := n/12+1
  obtain ⟨S,hs,T,hT,sc,tc,h⟩ := select (hl.trans
    (range_mono (show n ≤ 12*m by unfold m; omega))) n
  refine ⟨⟨L,S,T,hn,hl,ht,hh,hs,hT,sc,tc,?_⟩,rfl⟩
  intro c hc
  let A : ℤ := 2^(coarseR n + 2)
  have he : 2^(10:ℕ) * ((2:ℤ)^m * A) ≤ ↑(2^n : ℕ) := by
    unfold A
    rw [← pow_add,← pow_add,Nat.cast_pow,Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by decide) (by unfold m coarseR; omega)
  have hp : 0 < (2:ℤ)^m * A := by unfold A; positivity
  have hs' : 2 * (2:ℤ)^m * A < ↑(2^n : ℕ) := by linarith only [he,hp]
  obtain ⟨hw,hr⟩ := h c A (by unfold A; positivity) hs' hc
  refine ⟨?_,hr⟩
  push_cast at hw
  linarith only [hw,he,hp]

def Clean (p : Plan n) (Y : G n) : Prop :=
  variance (coarseR n) p.L Y ≤ (tol n)^2 ∧
  ∀ i ∈ p.S, variance (coarseR n) (p.L.erase i) Y ≤ (tol n)^2

def Sound (p : Plan n) (Y q : G n) : Prop :=
  Clean p Y ∧ Hits p.L p.T (2*2^fineR n p.L.card) (sectionVal Y q)

theorem coarse_lt (hn : 2048 ≤ n) : coarseR n < n := by unfold coarseR; omega

theorem Plan.fine_lt (p : Plan n) : fineR n p.L.card + 3 < n := by
  have := p.third
  have := p.half
  have := p.large
  unfold fineR
  omega

theorem tol_mul (n : ℕ) : tol n * 2^n = (2:ℚ)^coarseR n := by
  unfold tol coarseR
  rw [div_mul_eq_mul_div,one_mul,div_eq_iff (by positivity),← pow_add,
    Nat.sub_add_cancel (by omega)]

theorem clean_interior {p : Plan n} {Y : G n} (hc : Clean p Y) (q : G n) :
    Interior p.L (sectionVal Y q) := by
  have hn := p.large
  let a := 2^(n-3)
  have ha : 8*a = 2^n := by
    unfold a
    rw [show (8:ℕ) = 2^3 by decide,← pow_add,Nat.add_sub_of_le (by omega)]
  have he : 2^(coarseR n + 2) ≤ a := by
    apply Nat.pow_le_pow_right (by decide)
    unfold coarseR; omega
  have ht := coarse (coarse_lt hn).le (show 0 ≤ tol n by unfold tol; positivity)
    hc.1 (q-a) (show a ≤ 2^n by omega)
  by_contra! h
  have hz : mass p.L Y (q-a) a = 0 := by
    apply expect_eq_zero
    intro z hZ
    have hh : ¬ (Y*(num z : G n) + (q-a)).val < a := by
      rw [← add_sub_assoc,interval_spec _ (by omega)]
      intro hx
      exact h ⟨z,mem_powerset.mp hZ,by unfold sectionVal; omega,by unfold sectionVal; omega⟩
    simp [flag,hh]
  rw [hz] at ht
  have hh := (abs_le.mp ht).1
  have hpos : (0:ℚ) < 2^n := by positivity
  have hb : (2:ℚ)^coarseR n * 4 ≤ a := by
    rw [pow_add] at he
    exact_mod_cast he
  have he' : tol n = (2:ℚ)^coarseR n / 2^n := (eq_div_iff hpos.ne').mpr (tol_mul n)
  rw [he'] at hh
  field_simp at hh
  linarith [show (0:ℚ) < 2^coarseR n by positivity]

def label (p : Plan n) (Y : G n) : Word := p.S.filter fun i => high (Y*2^i)

private theorem start_small {p : Plan n} {Y Y' q q' : G n} (hy : Clean p Y)
    (hy' : Clean p Y') (hl : label p Y = label p Y')
    (he : ∀ z ⊆ p.L, high (sectionVal Y q z) ↔ high (sectionVal Y' q' z))
    (i : ℕ) (hi : i ∈ p.S) : SmallAt (Y'-Y) (2^(coarseR n+2)) i := by
  have hm : high (Y'*2^i) ↔ high (Y*2^i) := by
    have h : i ∈ label p Y' ↔ i ∈ label p Y := by rw [hl]
    simpa [label,hi] using h
  have hr : rate (p.L.erase i) Y' q' (Y'*2^i) = rate (p.L.erase i) Y q (Y*2^i) := by
    apply rate_eq
    · exact fun u hu => (he u ((mem_powerset.mp hu).trans (erase_subset _ _))).symm
    intro u hu
    have hs := mem_powerset.mp hu
    have hn : i ∉ u := fun h => notMem_erase i p.L (hs h)
    have h := (he (insert i u) (insert_subset (p.starts hi) (hs.trans (erase_subset _ _)))).symm
    have hx (b c : G n) : sectionVal b c (insert i u) =
        b*(num u : G n) + c + b*2^i := by
      unfold sectionVal num
      rw [sum_insert hn,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
      ring
    rwa [hx,hx] at h
  have hb := shift_bound (coarse_lt p.large) (by unfold tol; positivity)
    (hy'.2 i hi) (hy.2 i hi) hm hr
  refine ⟨gap (Y*2^i) (Y'*2^i),by simp [gap,sub_mul],?_⟩
  rw [tol_mul] at hb
  have h' : |((Y'*2^i).val:ℚ) - (Y*2^i).val| ≤ 2^(coarseR n + 2) := by
    rw [pow_add]
    linarith
  unfold gap
  exact_mod_cast h'

/-- The coefficient estimate obtained on the base section also works on
any other section with the same difference of multipliers. -/
theorem compare_sections {p : Plan n} {Y Y' q q' V V' a a' : G n}
    (hy : Clean p Y) (hy' : Clean p Y') (hl : label p Y = label p Y')
    (he : ∀ z ⊆ p.L, high (sectionVal Y q z) ↔ high (sectionVal Y' q' z))
    (hs : Sound p V a) (hv : V'-V = Y'-Y)
    (hf : ∀ z ⊆ p.L, high (sectionVal V a z) ↔ high (sectionVal V' a' z))
    (z : Word) (hz : z ⊆ p.L) :
    |gap (sectionVal V a z) (sectionVal V' a' z)| < 4*((2:ℤ)^fineR n p.L.card) := by
  have hc := p.control _ (start_small hy hy' hl he)
  rw [← hv] at hc
  have h := product_differences p.pins (clean_interior hs.1 a) hs.2 hf hc.1 hc.2 z hz
  push_cast at h
  linarith only [h]

end MiddleBit
