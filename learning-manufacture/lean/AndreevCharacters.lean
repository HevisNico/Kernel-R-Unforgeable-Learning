module

public import AndreevProduct
public import AndreevLocal
public import AndreevGenerator

/-! # Character coordinates for local tests

Take a discrete logarithm modulo a divisor of the group order. Its value
at zero is irrelevant. Every law about products and quotients below
requires the corresponding evaluations to be nonzero.
-/

@[expose] public section
noncomputable section
namespace Andreev
open Polynomial Finset
open scoped Classical

variable {K : Type} [Field K] {r : ℕ}

structure Coord (K : Type) [Field K] (r : ℕ) where
  val : K → ZMod r
  mul : ∀ {x y : K}, x ≠ 0 → y ≠ 0 → val (x * y) = val x + val y
  kernel : ∀ {x : K}, x ≠ 0 → (val x = 0 ↔ ∃ y, x = y ^ r)

namespace Coord

/-- Both character coordinates can be computed with one generator.
Use two powers by repeated squaring and at most r additional products. -/
def ofGenerator [Fintype K] [DecidableEq K] (hr : 0 < r)
    (div : r ∣ Fintype.card K - 1) (g : K) (hg : IsPrimitiveRoot g (Fintype.card K - 1)) :
    Coord K r := by
  let m := Fintype.card K - 1
  have pos : 0 < m := Nat.sub_pos_of_lt Fintype.one_lt_card
  let log := Generator.log m g
  have hlog (x : K) (hx : x ≠ 0) : g ^ log x = x := (Generator.log_spec hg hx).2
  have same {a b : ℕ} (e : g ^ a = g ^ b) : (a : ZMod r) = (b : ZMod r) := by
    apply (ZMod.natCast_eq_natCast_iff a b r).mpr
    apply Nat.ModEq.of_dvd div
    change a % m = b % m
    apply hg.pow_inj (Nat.mod_lt _ pos) (Nat.mod_lt _ pos)
    rw [hg.eq_orderOf, pow_mod_orderOf, pow_mod_orderOf, e]
  let value := fun x => ((Generator.residue m r g x).1 : ZMod r)
  have heq (x : K) (hx : x ≠ 0) : value x = (log x : ZMod r) := by
    unfold value
    rw [Generator.residue_spec hr div hg hx, ZMod.natCast_mod]
  refine ⟨value, ?_, ?_⟩
  · intro x y hx hy
    rw [heq _ (mul_ne_zero hx hy), heq _ hx, heq _ hy, ← Nat.cast_add]
    exact same (by rw [hlog _ (mul_ne_zero hx hy), pow_add, hlog _ hx, hlog _ hy])
  · intro x hx
    rw [heq x hx]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff (log x) r).mp h
      exact ⟨g ^ k, by rw [← pow_mul, mul_comm k, ← hk, hlog _ hx]⟩
    · rintro ⟨y, rfl⟩
      have hy : y ≠ 0 := by rintro rfl; exact hx (zero_pow hr.ne')
      have e : g ^ log (y ^ r) = g ^ (log y * r) := by
        rw [hlog _ hx, pow_mul, hlog _ hy]
      rw [same e, Nat.cast_mul, ZMod.natCast_self, mul_zero]

theorem exists_coord [Fintype K] (hr : 0 < r) (div : r ∣ Fintype.card K - 1) :
    Nonempty (Coord K r) := by
  obtain ⟨g, hg⟩ := primitive (K := K) (dvd_refl (Fintype.card K - 1))
  exact ⟨ofGenerator hr div g hg⟩

variable (c : Coord K r)

theorem one : c.val 1 = 0 := (c.kernel one_ne_zero).mpr ⟨1, (one_pow r).symm⟩

theorem div {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    c.val (x / y) = c.val x - c.val y := by
  rw [eq_sub_iff_add_eq, ← c.mul (div_ne_zero hx hy) hy, div_mul_cancel₀ _ hy]

theorem pow {x : K} (hx : x ≠ 0) (n : ℕ) : c.val (x ^ n) = n * c.val x := by
  induction n with
  | zero => simp [c.one]
  | succ n ih =>
    rw [pow_succ, c.mul (pow_ne_zero _ hx) hx, ih, Nat.cast_succ, add_mul, one_mul]

theorem product {ι : Type} (s : Finset ι) (f : ι → K) (hn : ∀ i ∈ s, f i ≠ 0) :
    c.val (∏ i ∈ s, f i) = ∑ i ∈ s, c.val (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [c.one]
  | @insert i s hi ih =>
    have h : ∀ j ∈ s, f j ≠ 0 := fun j hj => hn j (mem_insert_of_mem hj)
    rw [prod_insert hi, sum_insert hi, c.mul (hn i (mem_insert_self _ _))
      (prod_ne_zero_iff.mpr h), ih h]

theorem part_log {ι : Type} [Fintype ι] (G : ι → K[X]) (b : ι → Bool) (side : Bool)
    {x : K} (hn : (part univ G b side).eval x ≠ 0) :
    c.val ((part univ G b side).eval x) =
      ∑ i, if b i = side then c.val ((G i).eval x) else 0 := by
  rw [part, eval_prod] at hn ⊢
  rw [c.product _ _ (prod_ne_zero_iff.mp hn)]
  apply sum_congr rfl
  intro i _
  split <;> simp [c.one]

end Coord

variable {u w : K}

theorem control_log (c : Coord K 2) (h : u * w ≠ 0) (even : c.val (u * w) = 0) :
    Control u w ↔ c.val u = 0 := by
  have hu := left_ne_zero_of_mul h
  have hw := right_ne_zero_of_mul h
  rw [c.mul hu hw] at even
  refine ⟨fun e => (c.kernel hu).mpr e.1, fun e => ⟨(c.kernel hu).mp e, ?_⟩⟩
  exact (c.kernel hw).mp (by rwa [e, zero_add] at even)

theorem clause_log (c : Coord K 3) (hu : u ≠ 0) (hw : w ≠ 0) :
    Clause u w ↔ c.val u - c.val w ≠ 0 := by
  rw [← c.div hu hw]
  exact not_congr (c.kernel (div_ne_zero hu hw)).symm

end Andreev
