module

public import SixFifthsCounting
public import SixFifthsMain
public import Mathlib.Data.Finset.Sort

/-! General `n`: restriction to `n' = 10⌊n/10⌋` ("Conclusion of the lower
bound" in cut.tex). Write `x = 2^{n-n'} x'` and `y = y'` with `x', y' < 2^{n'}`.
Then bit `n-1` of `xy` is bit `n'-1` of `x'y'`. The order `π` induces an order
`ρ` on the `2n'` retained inputs; each cut of `ρ` is realised by a cut of `π`,
and restriction cannot increase the number of residuals. With `n' = 5G`,
`G = 2⌊n/10⌋` even, the case `n = 5G` gives the residual bound for every
large `n`, which is the interface `ResidualBound` of the top-level assembly. -/
@[expose] public section
noncomputable section
namespace SixFifths
open Finset MiddleBit
open scoped Classical

namespace Restrict

variable {m n a : ℕ}

/-- Each cut of the induced order is realised by a cut of the old order. -/
theorem induced (π : Order n) (f : Input m → Input n) (hf : Function.Injective f) :
    ∃ ρ : Order m, ∀ h ≤ 2*m, ∃ k, ∀ j, (π (f j)).val < k ↔ (ρ j).val < h := by
  let g := fun j => π (f j)
  let s := univ.image g
  have hc : s.card = 2*m := by
    unfold s
    rw [card_image_of_injective _ (show Function.Injective g from π.injective.comp hf),card_univ]
    simp [Input,two_mul]
  let e := fun j => (⟨g j,mem_image_of_mem _ (mem_univ _)⟩ : s)
  have he : Function.Bijective e := by
    constructor
    · exact fun _ _ h => hf (π.injective (congrArg Subtype.val h))
    rintro ⟨x,hx⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact ⟨j,rfl⟩
  let o := s.orderIsoOfFin hc
  let ρ : Order m := (Equiv.ofBijective e he).trans o.symm.toEquiv
  refine ⟨ρ,fun h hh => ?_⟩
  by_cases ht : h < 2*m
  · let b : Fin (2*m) := ⟨h,ht⟩
    refine ⟨(o b).val.val,fun j => ?_⟩
    change e j < o b ↔ o.symm (e j) < b
    rw [← o.lt_iff_lt (x := o.symm (e j)),o.apply_symm_apply]
  refine ⟨2*n,fun j => ?_⟩
  exact iff_of_true (π (f j)).isLt ((ρ j).isLt.trans_le (by omega))

/-- The retained inputs: digit `i` of `x'` is digit `i+a` of `x`, digit `i`
of `y'` is digit `i` of `y`. -/
def place (ha : m + a = n) : Input m → Input n
  | .inl i => .inl ⟨i.val + a, by omega⟩
  | .inr i => .inr ⟨i.val, by omega⟩

theorem place_inj (ha : m + a = n) : Function.Injective (place ha) := by
  intro j k
  cases j <;> cases k <;> simp [place, Fin.ext_iff]

/-- Multiplication by `2^a`. -/
def shift (a : ℕ) (s : Word) : Word := s.image (· + a)

theorem num_shift (s : Word) (a : ℕ) : num (shift a s) = num s * 2^a := by
  unfold shift num
  rw [sum_image (fun i _ j _ he => Nat.add_right_cancel he), sum_mul]
  exact sum_congr rfl fun _ _ => pow_add _ _ _

/-- The padded reference pair `(2^a x', y')`. -/
def liftZ (a : ℕ) (z : Pair) : Pair := (shift a z.1, z.2)

/-- The padded completion, keeping only the digits below `n'`. -/
def liftB (m a : ℕ) (b : Pair) : Pair := (shift a (b.1 ∩ range m), b.2 ∩ range m)

theorem liftZ_mem (ha : m + a = n) {z : Pair} (hz : z ∈ space m) : liftZ a z ∈ space n := by
  obtain ⟨hx, hy⟩ := mem_product.mp hz
  refine mem_product.mpr ⟨mem_powerset.mpr fun j hj => ?_, mem_powerset.mpr fun j hj => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    have := mem_range.mp (mem_powerset.mp hx hi)
    exact mem_range.mpr (by omega)
  · have := mem_range.mp (mem_powerset.mp hy hj)
    exact mem_range.mpr (by omega)

theorem fill_shift {z1 b1 L L' : Word} (hz : z1 ⊆ range m) (hL' : L' ⊆ range m)
    (hLL : ∀ i < m, i ∈ L' ↔ i + a ∈ L) :
    fill (shift a z1) L (shift a (b1 ∩ range m)) = shift a (fill z1 L' b1) := by
  ext j
  simp only [fill, shift, mem_union, mem_sdiff, mem_inter, mem_image, mem_range]
  constructor
  · rintro (⟨⟨i, hi, rfl⟩, hj⟩ | ⟨⟨i, ⟨hb, him⟩, rfl⟩, hj⟩)
    · exact ⟨i, Or.inl ⟨hi, fun h => hj ((hLL i (mem_range.mp (hz hi))).mp h)⟩, rfl⟩
    · exact ⟨i, Or.inr ⟨hb, (hLL i him).mpr hj⟩, rfl⟩
  · rintro ⟨i, (⟨hi, hn⟩ | ⟨hb, hl⟩), rfl⟩
    · exact Or.inl ⟨⟨i, hi, rfl⟩, fun h => hn ((hLL i (mem_range.mp (hz hi))).mpr h)⟩
    · have him := mem_range.mp (hL' hl)
      exact Or.inr ⟨⟨i, ⟨hb, him⟩, rfl⟩, (hLL i him).mp hl⟩

theorem fill_cut {z2 b2 R R' : Word} (hz : z2 ⊆ range m) (hR' : R' ⊆ range m)
    (hRR : ∀ i < m, i ∈ R' ↔ i ∈ R) :
    fill z2 R (b2 ∩ range m) = fill z2 R' b2 := by
  ext j
  simp only [fill, mem_union, mem_sdiff, mem_inter, mem_range]
  constructor
  · rintro (⟨hz2, hn⟩ | ⟨⟨hb, hm⟩, hr⟩)
    · exact Or.inl ⟨hz2, fun h => hn ((hRR j (mem_range.mp (hz hz2))).mp h)⟩
    · exact Or.inr ⟨hb, (hRR j hm).mpr hr⟩
  · rintro (⟨hz2, hn⟩ | ⟨hb, hr⟩)
    · exact Or.inl ⟨hz2, fun h => hn ((hRR j (mem_range.mp (hz hz2))).mpr h)⟩
    · have hm := mem_range.mp (hR' hr)
      exact Or.inr ⟨⟨hb, hm⟩, (hRR j hm).mp hr⟩

/-- Restriction cannot increase the number of residuals: for the induced
order `ρ` and the corresponding cut `k` of `π`, every residual of `ρ` at `h`
is a residual of `π` at `k`, read on padded completions. -/
theorem rows_le_rows (hm : 1 ≤ m) (ha : m + a = n) {π : Order n} {ρ : Order m} {h k : ℕ}
    (hk : ∀ j, (π (place ha j)).val < k ↔ (ρ j).val < h) :
    (rows m (left ρ h) (right ρ h)).card ≤ (rows n (left π k) (right π k)).card := by
  have hL : ∀ i < m, i ∈ left ρ h ↔ i + a ∈ left π k := by
    intro i hi
    have e1 := mem_left ρ h ⟨i, hi⟩
    have e2 := mem_left π k ⟨i + a, by omega⟩
    have e3 := hk (.inl ⟨i, hi⟩)
    dsimp only at e1 e2
    rw [e1, e2, ← not_iff_not, not_le, not_le]
    exact e3.symm
  have hR : ∀ i < m, i ∈ right ρ h ↔ i ∈ right π k := by
    intro i hi
    have e1 := mem_right ρ h ⟨i, hi⟩
    have e2 := mem_right π k ⟨i, by omega⟩
    have e3 := hk (.inr ⟨i, hi⟩)
    dsimp only at e1 e2
    rw [e1, e2, ← not_iff_not, not_le, not_le]
    exact e3.symm
  have hcard : Fintype.card ↥(rows n (left π k) (right π k)) =
      (rows n (left π k) (right π k)).card := Fintype.card_coe _
  rw [← hcard]
  apply row_transfer (fun (f : ↥(rows n (left π k) (right π k))) b => f.1 (liftB m a b))
  intro z hz
  refine ⟨⟨row n (left π k) (right π k) (liftZ a z), mem_image_of_mem _ (liftZ_mem ha hz)⟩,
    fun b => ?_⟩
  obtain ⟨hx, hy⟩ := mem_product.mp hz
  have hx' := mem_powerset.mp hx
  have hy' := mem_powerset.mp hy
  change row m _ _ z b = row n _ _ (liftZ a z) (liftB m a b)
  unfold row
  rw [high_iff hm, high_iff (by omega)]
  unfold productBit
  simp only [liftZ, liftB]
  rw [fill_shift hx' (left_sub ρ h) hL, fill_cut hy' (right_sub ρ h) hR, num_shift,
    show num (fill z.1 (left ρ h) b.1) * 2^a * num (fill z.2 (right ρ h) b.2) =
      num (fill z.1 (left ρ h) b.1) * num (fill z.2 (right ρ h) b.2) * 2^a by ring,
    Nat.testBit_mul_two_pow, show n - 1 - a = m - 1 by omega]
  simp [show a ≤ n - 1 by omega]

/-- **Restriction.** For `1 ≤ n' ≤ n` and every order `π` on the `2n` inputs
there is an order `ρ` on the `2n'` inputs such that every cut of `ρ` has at
most as many residuals as some cut of `π`. -/
theorem restrict (hm : 1 ≤ m) (ha : m + a = n) (π : Order n) :
    ∃ ρ : Order m, ∀ h ≤ 2*m, ∃ k,
      (rows m (left ρ h) (right ρ h)).card ≤ (rows n (left π k) (right π k)).card := by
  obtain ⟨ρ, ho⟩ := induced π (place ha) (place_inj ha)
  refine ⟨ρ, fun h hh => ?_⟩
  obtain ⟨k, hk⟩ := ho h hh
  exact ⟨k, rows_le_rows hm ha hk⟩

end Restrict

/-- **The residual bound for every large `n`.** With `n' = 10⌊n/10⌋ = 5G`,
`G = 2⌊n/10⌋` even: `2^{⌊6n/5⌋} ≤ 2^{11} 2^{6G} ≤ 2^{c₀+11} R_π(k)`, where
`c₀ = cExp (2^20 + 1)`. -/
theorem residualBound : ResidualBound := by
  obtain ⟨c0, G0, hG⟩ : ∃ c0 G0 : ℕ, ∀ G ≥ G0, Even G → ∀ π : Order (5 * G),
      ∃ h ≤ 2 * (5 * G), 2^(6 * G) ≤ 2^c0 * (rows (5 * G) (left π h) (right π h)).card :=
    ⟨_, rows_five⟩
  refine residualBound_of_nat (c0 + 11) (10 * G0 + 10) fun n hn π => ?_
  obtain ⟨ρ, hρ⟩ := Restrict.restrict (m := 5 * (2 * (n / 10))) (a := n - 10 * (n / 10))
    (by omega) (by omega) π
  obtain ⟨h, hh, hr⟩ := hG (2 * (n / 10)) (by omega) (even_two_mul _) ρ
  obtain ⟨k, hk⟩ := hρ h hh
  refine ⟨k, ?_⟩
  calc 2^(6 * n / 5) ≤ 2^(6 * (2 * (n / 10))) * 2^11 := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ 2^c0 * (rows (5 * (2 * (n / 10))) (left ρ h) (right ρ h)).card * 2^11 := by gcongr
    _ ≤ 2^c0 * (rows n (left π k) (right π k)).card * 2^11 := by gcongr
    _ = (rows n (left π k) (right π k)).card * 2^(c0 + 11) := by ring

end SixFifths
