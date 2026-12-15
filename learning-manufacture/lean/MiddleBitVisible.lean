module

public import MiddleBitRows
public import Mathlib.Data.Fintype.Pi

/-! A 135-bit code for a probe. Store the half and the low 134 bits
of the bin number. Close residues with equal codes are in the same bin,
even for windows clipped at the low end of a word. -/
@[expose] public section
noncomputable section
namespace MiddleBit
open Finset
open scoped Classical

variable {n t i r : ℕ} {u v X Y x y : Word} {z z' : Pair} {p : Plan n}

abbrev Tag := Bool × Fin (2^134)

def tag (t : ℕ) (a : G n) : Tag :=
  (decide (high a),⟨a.val / 2^(n-t-1) % 2^134,Nat.mod_lt _ (by positivity)⟩)

def stamps (n t : ℕ) (Q x : Word) (i : Q) : Tag := tag t (val n x * 2^i.val)

def Close (r : ℕ) (a b : G n) : Prop :=
  ∃ d : ℤ, (d : G n) = b-a ∧ |d| < 8 * 2^r

private theorem to_close {a b a' b' x y : G n}
    (h : |gap a b| < 4*((2:ℤ)^r)) (h' : |gap a' b'| < 4*((2:ℤ)^r))
    (he : (b'-a')-(b-a) = y-x ∨ (b'-a')-(b-a) = x-y) : Close r x y := by
  rw [abs_lt] at h h'
  rcases he with he | he
  · exact ⟨gap a' b' - gap a b,by simpa [gap] using he,by rw [abs_lt]; omega⟩
  refine ⟨gap a b - gap a' b',?_,by rw [abs_lt]; omega⟩
  simp only [gap,Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [← neg_sub (b'-a') (b-a),he,neg_sub]

theorem Together.closeY (h : Together p u v X Y z z') (hl : p.L ⊆ u) (hx : X ⊆ u)
    (hi : i ∈ X) :
    Close (fineR n p.L.card) (val n z.2 * 2^i) (val n z'.2 * 2^i) := by
  refine to_close (h.base hl) (h.moveX hl hx hi) ?_
  simp only [product,flipX,val_toggle,agree_on h.mat.xs (hx hi)]
  split
  · right; ring
  left; ring

theorem Together.closeX (h : Together p u v X Y z z') (hl : p.L ⊆ u) (hy : Y ⊆ v)
    (hi : i ∈ Y) :
    Close (fineR n p.L.card) (val n z.1 * 2^i) (val n z'.1 * 2^i) := by
  refine to_close (h.base hl) (h.moveY hl hy hi) ?_
  simp only [product,flipY,val_toggle,agree_on h.mat.ys (hy hi)]
  split
  · right; ring
  left; ring

private theorem bin_eq {a b : ℕ} (h : a < b+2^132*2^r) :
    a / 2^r < b / 2^r + 2^134 := by
  have hh := Nat.div_le_div_right (c := 2^r) h.le
  rw [mul_comm (2^132),Nat.add_mul_div_left _ _ (by positivity)] at hh
  omega

private theorem tag_eq {a b : G n} (p : Plan n)
    (hc : Close (fineR n p.L.card) a b) (he : tag p.L.card a = tag p.L.card b) :
    a.val / 2^(n-p.L.card-1) = b.val / 2^(n-p.L.card-1) := by
  have hs : high a ↔ high b := by
    simpa [tag] using congrArg Prod.fst he
  have hm := congrArg (fun c : Tag => c.2.val) he
  change a.val / 2^(n-p.L.card-1) % 2^134 = b.val / 2^(n-p.L.card-1) % 2^134 at hm
  obtain ⟨d,hd,hb⟩ := hc
  have hdiv : ((2^n : ℕ) : ℤ) ∣ gap a b - d := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [gap,hd]
  have hw : (8:ℤ)*2^fineR n p.L.card ≤ ↑(2^(n-1) : ℕ) := by
    have := p.third
    have := p.half
    have := p.large
    rw [show (8:ℤ) = 2^3 by decide,← pow_add,Nat.cast_pow,Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by decide) (by unfold fineR; omega)
  have heq : gap a b = d := by
    apply sub_eq_zero.mp
    apply Int.eq_zero_of_abs_lt_dvd hdiv
    have hn := p.large
    have hl : 2^(n-1)*2 = (2:ℕ)^n := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    have := a.val_lt
    have := b.val_lt
    unfold gap high at *
    rw [abs_lt] at hb ⊢
    omega
  have hk : (8:ℤ) * 2^fineR n p.L.card = ↑(2^132*2^(n-p.L.card-1) : ℕ) := by
    have := p.large
    have := p.half
    rw [show (8:ℤ) = 2^3 by decide,← pow_add,← pow_add,Nat.cast_pow,Nat.cast_ofNat,
      show 3+fineR n p.L.card = 132+(n-p.L.card-1) by unfold fineR; omega]
  rw [← heq,hk,abs_lt] at hb
  unfold gap at hb
  have h₁ := bin_eq (r := n-p.L.card-1) (a := a.val) (b := b.val) (by omega)
  have h₂ := bin_eq (r := n-p.L.card-1) (a := b.val) (b := a.val) (by omega)
  omega

theorem digit_window {j : ℕ} (h : sees n t i j) (x : Word) :
    ((val n x * 2^i).val / 2^(n-t-1)).testBit (i+j-(n-t-1)) = true ↔ j ∈ x := by
  unfold sees at h
  have he : val n x * 2^i = ((num x * 2^i : ℕ) : G n) := by simp [val]
  rw [he,ZMod.val_natCast,Nat.testBit_div_two_pow,
    Nat.sub_add_cancel (by omega),Nat.testBit_mod_two_pow,Nat.testBit_mul_two_pow]
  simp [h.1,num_bit]

def Covers (n t : ℕ) (V Q : Word) : Prop :=
  Q ⊆ V ∧ Q.card ≤ 24 ∧ ∀ i ∈ V, ∀ j, sees n t i j → ∃ k ∈ Q, sees n t k j

theorem make_probes (hv : v ⊆ range n) (ht : n ≤ 3*t) :
    ∃ Q, Covers n t v Q := by
  obtain ⟨Q,hq,hc,he⟩ := probes (k := 12) (m := n/12+1) (t := t)
    (hv.trans (range_mono (by omega))) (by omega) n
  exact ⟨Q,hq,hc,he⟩

theorem outside_hidden (p : Plan n) (h : Covers n p.L.card v Y)
    (hx : x ⊆ range n) (hy : y ⊆ range n) (hs : x ∩ u = y ∩ u)
    (hc : ∀ i ∈ Y, Close (fineR n p.L.card) (val n x * 2^i) (val n y * 2^i))
    (he : stamps n p.L.card Y x = stamps n p.L.card Y y) :
    x \ hidden n p.L.card u v = y \ hidden n p.L.card u v := by
  ext j
  by_cases hj : j ∈ u
  · simp [agree_on hs hj]
  by_cases hn : j < n
  · by_cases hf : ∀ i ∈ v, ¬sees n p.L.card i j
    · have hhid : j ∈ hidden n p.L.card u v := mem_hidden.mpr ⟨hn,hj,hf⟩
      simp [hhid]
    push Not at hf
    obtain ⟨i,hi,hw⟩ := hf
    obtain ⟨k,hk,hk'⟩ := h.2.2 i hi j hw
    have heq := tag_eq p (hc k hk) (congrFun he ⟨k,hk⟩)
    have hbit : j ∈ x ↔ j ∈ y := by rw [← digit_window hk',← digit_window hk',heq]
    simp [hbit]
  have h₁ : j ∉ x := fun he => hn (mem_range.mp (hx he))
  have h₂ : j ∉ y := fun he => hn (mem_range.mp (hy he))
  simp [h₁,h₂]

end MiddleBit
