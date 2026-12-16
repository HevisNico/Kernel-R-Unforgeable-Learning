module

public import AndreevBitField
public import AndreevBitPrime

/-! # Finite sums and products with bounded intermediate results -/

@[expose] public section
namespace Andreev.BitProgram
open Finset Families

def sumMod (p n : ℕ) (f : ℕ → ℕ) := (∑ i ∈ range n, f i) % max 1 p
def prodMod (p n : ℕ) (f : ℕ → ℕ) := (∏ i ∈ range n, f i) % max 1 p

variable {p n : ℕ} [NeZero p]

theorem sum_val {f : ℕ → ℕ} {a : Fin n → ZMod p}
    (eq : ∀ i : Fin n, (f i.val : ZMod p) = a i) :
    sumMod p n f = (∑ i, a i).val := by
  rw [sumMod, max_eq_right (NeZero.pos p), ← ZMod.val_natCast, Nat.cast_sum,
    ← Fin.sum_univ_eq_sum_range (fun i => (f i : ZMod p))]
  simp only [eq]

theorem prod_val {f : ℕ → ℕ} {a : Fin n → ZMod p}
    (eq : ∀ i : Fin n, (f i.val : ZMod p) = a i) :
    prodMod p n f = (∏ i, a i).val := by
  rw [prodMod, max_eq_right (NeZero.pos p), ← ZMod.val_natCast, Nat.cast_prod,
    ← Fin.prod_univ_eq_prod_range (fun i => (f i : ZMod p))]
  simp only [eq]

namespace Fast

variable {A : Type} [Width A] {q m : A → ℕ} {f : A × ℕ → ℕ}

theorem bounded {s : A → ℕ} {b : A × ℕ × ℕ → ℕ}
    (hm : Fast m) (hs : Fast s) (hb : Fast b) (hq : Fast q)
    (u : A → ℕ → ℕ) (base : ∀ x, s x = u x 0)
    (step : ∀ x i, i < m x → b (x,i,u x i) = u x (i+1))
    (cap : ∀ x i, i ≤ m x → u x i ≤ q x) :
    Fast (fun x => u x (m x)) := by
  obtain ⟨_, _, _, hp, le⟩ := hq
  apply iterate hm hs hb u base step hp
  exact fun x k h i hi => (Nat.succ_le_succ (cap x i hi)).trans (le x k h).2

theorem sum (hq : Fast q) (hm : Fast m) (hf : Fast f) :
    Fast (fun x => sumMod (q x) (m x) (fun i => f (x,i))) := by
  have cap := (constNat 1).max hq
  let body : A × ℕ × ℕ → ℕ := fun z => (z.2.2 + f (z.1,z.2.1)) % Max.max 1 (q z.1)
  have st : Fast body := ((snd.comp snd).add (hf.comp (fst.pair (fst.comp snd)))).mod
    (cap.comp fst)
  refine bounded hm zero st cap (fun x i => sumMod (q x) i (fun j => f (x,j)))
    (fun _ => by simp [sumMod]) (fun x i _ => ?_) (fun x i _ => ?_)
  · simp only [body, sumMod, sum_range_succ, Nat.mod_add_mod]
  · exact (Nat.mod_lt _ (show 0 < Max.max 1 (q x) by omega)).le

theorem prod (hq : Fast q) (hm : Fast m) (hf : Fast f) :
    Fast (fun x => prodMod (q x) (m x) (fun i => f (x,i))) := by
  have cap := (constNat 1).max hq
  let body : A × ℕ × ℕ → ℕ := fun z => z.2.2 * f (z.1,z.2.1) % Max.max 1 (q z.1)
  have st : Fast body := ((snd.comp snd).mul (hf.comp (fst.pair (fst.comp snd)))).mod
    (cap.comp fst)
  refine bounded hm ((constNat 1).mod cap) st cap (fun x i => prodMod (q x) i (fun j => f (x,j)))
    (fun _ => by simp [prodMod]) (fun x i _ => ?_) (fun x i _ => ?_)
  · simp only [body, prodMod, prod_range_succ, Nat.mod_mul_mod]
  · exact (Nat.mod_lt _ (show 0 < Max.max 1 (q x) by omega)).le

end Fast
end Andreev.BitProgram
