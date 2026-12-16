module

public import SixFifthsLiftTwo
public import SixFifthsRecoveryCount
public import MiddleBitVisible

/-! The final bin count of Lemma "Comparison". The top `q+1` digits of
`2^j x mod N` are the digits of `x` in the window of an unread digit `j`
of the other word. Residues within `R` of a fixed one meet at most
`2R/2^(n-q-1) + 1` bins of width `2^(n-q-1)`. Since the windows of the
probes cover all visible digits, a bounded number of probes leaves a
bounded number of visible patterns. -/
@[expose] public section
noncomputable section
namespace SixFifths
open Finset MiddleBit
open scoped BigOperators Classical

variable {n : ℕ}

/-- The bin of a residue at precision `q`: its top `q+1` digits. -/
def bin (n q : ℕ) (a : G n) : ℕ := a.val / 2^(n-q-1)

theorem cabs_sub_le (a b : G n) : cabs (a - b) ≤ cabs a + cabs b := by
  have hr : ((a.valMinAbs - b.valMinAbs : ℤ) : G n) = a - b := by
    rw [Int.cast_sub,ZMod.coe_valMinAbs,ZMod.coe_valMinAbs]
  have h := cabs_le_abs hr
  have h1 := abs_sub (a.valMinAbs) (b.valMinAbs)
  have ha : ((cabs a : ℕ) : ℤ) = |a.valMinAbs| := by rw [cabs_eq,Int.natCast_natAbs]
  have hb : ((cabs b : ℕ) : ℤ) = |b.valMinAbs| := by rw [cabs_eq,Int.natCast_natAbs]
  omega

theorem cabs_neg_le (a : G n) : cabs (-a) ≤ cabs a := by
  have hr : ((-a.valMinAbs : ℤ) : G n) = -a := by rw [Int.cast_neg,ZMod.coe_valMinAbs]
  have h := cabs_le_abs hr
  rw [abs_neg] at h
  have ha : ((cabs a : ℕ) : ℤ) = |a.valMinAbs| := by rw [cabs_eq,Int.natCast_natAbs]
  omega

theorem cabs_neg (a : G n) : cabs (-a) = cabs a :=
  le_antisymm (cabs_neg_le a) (by simpa using cabs_neg_le (-a))

/-- Residues within `R` of `a₀` meet at most `2R/w + 1` bins of width
`w = 2^(n-q-1)`, when `w` divides `2R`. -/
theorem bins_near {q : ℕ} (hq : q < n) (a₀ : G n) {R : ℕ} (hR : 2*R ≤ 2^n)
    (hw : 2^(n-q-1) ∣ 2*R) :
    ∃ B : Finset ℕ, B.card ≤ 2*R / 2^(n-q-1) + 1 ∧
      ∀ a : G n, cabs (a - a₀) < R → bin n q a ∈ B := by
  set w := 2^(n-q-1)
  set M := 2^(q+1)
  have hN : 2^n = w * M := by
    simp only [w,M]; rw [← pow_add]; congr 1; omega
  have hwpos : 0 < w := by positivity
  set c := (a₀ - (R : G n)).val
  refine ⟨(Icc (c/w) (c/w + 2*R/w)).image (· % M),card_image_le.trans (by rw [Nat.card_Icc,add_assoc,Nat.add_sub_cancel_left]),?_⟩
  intro a ha
  set δ := a - a₀
  have hRn : R < 2^n := by
    rcases Nat.eq_zero_or_pos R with h0 | h0
    · subst h0; exact absurd ha (Nat.not_lt_zero _)
    · omega
  have hRv : ((R : ℕ) : G n).val = R := ZMod.val_natCast_of_lt hRn
  set s := (δ + (R : G n)).val
  have hs : s < 2*R := by
    have hδ := ZMod.val_lt δ
    unfold cabs at ha
    simp only [s]
    rw [val_add',hRv]
    split_ifs <;> omega
  have hcs : ((c + s : ℕ) : G n) = a := by
    simp only [c,s,δ]
    push_cast
    simp only [ZMod.natCast_zmod_val]
    ring
  have hav : a.val = (c + s) % (w * M) := by
    rw [← hcs,ZMod.val_natCast,hN]
  have hb : bin n q a = (c + s) / w % M := by
    unfold bin
    rw [hav]
    exact Nat.mod_mul_right_div_self _ _ _
  rw [hb]
  refine mem_image_of_mem _ (mem_Icc.mpr ⟨Nat.div_le_div_right (by omega),?_⟩)
  obtain ⟨k,hk⟩ := hw
  calc (c + s) / w ≤ (c + 2*R) / w := Nat.div_le_div_right (by omega)
    _ = c / w + 2*R / w := by
      rw [hk,Nat.add_mul_div_left _ _ hwpos,Nat.mul_div_cancel_left _ hwpos]

/-- Equal bins at the probes determine the visible digits. -/
theorem vis_of_bins {q : ℕ} {u v Qx Qy : Word} (hu : u ⊆ range n) (hv : v ⊆ range n)
    (covx : ∀ i ∈ u, ∀ k, sees n q i k → ∃ j ∈ Qx, sees n q j k)
    (covy : ∀ i ∈ v, ∀ k, sees n q i k → ∃ j ∈ Qy, sees n q j k) {z z' : Pair}
    (hbx : ∀ j ∈ Qy, bin n q (val n z.1 * 2^j) = bin n q (val n z'.1 * 2^j))
    (hby : ∀ i ∈ Qx, bin n q (val n z.2 * 2^i) = bin n q (val n z'.2 * 2^i)) :
    vis n u v (hiddenX n q u v) (hiddenY n q u v) z =
      vis n u v (hiddenX n q u v) (hiddenY n q u v) z' := by
  rw [hiddenX_eq hv,hiddenY_eq hu hv]
  simp only [vis]
  refine Prod.ext ?_ ?_
  · ext k
    simp only [mem_inter,mem_sdiff,mem_range]
    constructor
    · rintro ⟨hk,⟨hn,hku⟩,hh⟩
      have : ∃ i ∈ v, sees n q i k := by
        by_contra hc
        push Not at hc
        exact hh (mem_hidden.mpr ⟨hn,hku,hc⟩)
      obtain ⟨i,hi,hs⟩ := this
      obtain ⟨j,hj,hs'⟩ := covy i hi k hs
      refine ⟨?_,⟨hn,hku⟩,hh⟩
      rw [← digit_window hs'] at hk ⊢
      rwa [← bin,← hbx j hj]
    · rintro ⟨hk,⟨hn,hku⟩,hh⟩
      have : ∃ i ∈ v, sees n q i k := by
        by_contra hc
        push Not at hc
        exact hh (mem_hidden.mpr ⟨hn,hku,hc⟩)
      obtain ⟨i,hi,hs⟩ := this
      obtain ⟨j,hj,hs'⟩ := covy i hi k hs
      refine ⟨?_,⟨hn,hku⟩,hh⟩
      rw [← digit_window hs'] at hk ⊢
      rwa [← bin,hbx j hj]
  · ext k
    simp only [mem_inter,mem_sdiff,mem_range]
    constructor
    · rintro ⟨hk,⟨hn,hkv⟩,hh⟩
      have : ∃ i ∈ u, sees n q i k := by
        by_contra hc
        push Not at hc
        exact hh (mem_hidden.mpr ⟨hn,hkv,hc⟩)
      obtain ⟨i,hi,hs⟩ := this
      obtain ⟨j,hj,hs'⟩ := covx i hi k hs
      refine ⟨?_,⟨hn,hkv⟩,hh⟩
      rw [← digit_window hs'] at hk ⊢
      rwa [← bin,← hby j hj]
    · rintro ⟨hk,⟨hn,hkv⟩,hh⟩
      have : ∃ i ∈ u, sees n q i k := by
        by_contra hc
        push Not at hc
        exact hh (mem_hidden.mpr ⟨hn,hkv,hc⟩)
      obtain ⟨i,hi,hs⟩ := this
      obtain ⟨j,hj,hs'⟩ := covx i hi k hs
      refine ⟨?_,⟨hn,hkv⟩,hh⟩
      rw [← digit_window hs'] at hk ⊢
      rwa [← bin,hby j hj]

theorem card_image_factor {α β γ : Type} [DecidableEq β] [DecidableEq γ] (S : Finset α)
    (f : α → β) (g : α → γ) (h : ∀ a ∈ S, ∀ b ∈ S, g a = g b → f a = f b) :
    (S.image f).card ≤ (S.image g).card := by
  have h1 : S.image f = (S.image fun a => (g a,f a)).image Prod.snd := by
    rw [image_image]; rfl
  rw [h1]
  refine card_image_le.trans (card_le_card_of_injOn Prod.fst ?_ ?_)
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact mem_image_of_mem g ha
  · intro x hx y hy hxy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (show x ∈ _ from hx)
    obtain ⟨b,hb,rfl⟩ := mem_image.mp (show y ∈ _ from hy)
    have : g a = g b := hxy
    rw [this,h a ha b hb this]

/-- The bin count: if every reference of `S` lies within `R` of `z₀` at
every probe, then `S` has at most `(2R/2^(n-q-1) + 1)^(|Qx|+|Qy|)` visible
patterns. -/
theorem vis_count {q : ℕ} (hq : q < n) {u v Qx Qy : Word} (hu : u ⊆ range n)
    (hv : v ⊆ range n)
    (covx : ∀ i ∈ u, ∀ k, sees n q i k → ∃ j ∈ Qx, sees n q j k)
    (covy : ∀ i ∈ v, ∀ k, sees n q i k → ∃ j ∈ Qy, sees n q j k)
    {R : ℕ} (hR : 2*R ≤ 2^n) (hw : 2^(n-q-1) ∣ 2*R) (S : Finset Pair) (z₀ : Pair)
    (hx : ∀ z ∈ S, ∀ j ∈ Qy, cabs (val n z.1 * 2^j - val n z₀.1 * 2^j) < R)
    (hy : ∀ z ∈ S, ∀ i ∈ Qx, cabs (val n z.2 * 2^i - val n z₀.2 * 2^i) < R) :
    (S.image (vis n u v (hiddenX n q u v) (hiddenY n q u v))).card ≤
      (2*R / 2^(n-q-1) + 1)^(Qy.card + Qx.card) := by
  set L := 2*R / 2^(n-q-1) + 1
  have hB := fun a₀ => bins_near hq a₀ hR hw
  choose B hBc hBm using hB
  let Φ := fun z : Pair => ((fun j : Qy => bin n q (val n z.1 * 2^j.val)),
    (fun i : Qx => bin n q (val n z.2 * 2^i.val)))
  have hfac : ∀ a ∈ S, ∀ b ∈ S, Φ a = Φ b →
      vis n u v (hiddenX n q u v) (hiddenY n q u v) a =
        vis n u v (hiddenX n q u v) (hiddenY n q u v) b := by
    intro a _ b _ hab
    have h1 := congrArg Prod.fst hab
    have h2 := congrArg Prod.snd hab
    refine vis_of_bins hu hv covx covy (fun j hj => ?_) (fun i hi => ?_)
    · exact congrFun h1 ⟨j,hj⟩
    · exact congrFun h2 ⟨i,hi⟩
  refine (card_image_factor S _ Φ hfac).trans ?_
  have hsub : S.image Φ ⊆ Fintype.piFinset (fun j : Qy => B (val n z₀.1 * 2^j.val)) ×ˢ
      Fintype.piFinset (fun i : Qx => B (val n z₀.2 * 2^i.val)) := by
    intro x hxS
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hxS
    refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_,
      Fintype.mem_piFinset.mpr fun i => ?_⟩
    · exact hBm _ _ (hx z hz j.val j.2)
    · exact hBm _ _ (hy z hz i.val i.2)
  refine (card_le_card hsub).trans ?_
  rw [card_product,Fintype.card_piFinset,Fintype.card_piFinset,pow_add]
  refine Nat.mul_le_mul ?_ ?_
  · refine (prod_le_pow_card _ _ L fun j _ => hBc _).trans_eq ?_
    rw [card_univ,Fintype.card_coe]
  · refine (prod_le_pow_card _ _ L fun i _ => hBc _).trans_eq ?_
    rw [card_univ,Fintype.card_coe]

end SixFifths
