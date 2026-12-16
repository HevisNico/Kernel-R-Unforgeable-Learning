module

public import AndreevBitReorder
public import AndreevBitControlSearch

/-! # Unconditional polynomial bit complexity of the entire site selector

The program works with stacks, lists and masks. The semantic theorem
matches all four lists with the ordered field construction, including
the default entries when the requested size exceeds the supply.
-/

@[expose] public section
namespace Andreev.BitProgram.Forward

def allowed (z : Config) := z.1.Prime ∧ z.2.1 ≠ 0 ∧ 2 ∣ z.1-1 ∧ 3 ∣ z.1-1

instance : DecidablePred allowed := fun z => by unfold allowed; infer_instance

def firstData (z : Config) : Auxiliary.Data :=
  (z, Bases.run (z.1,z.2.1) (z.2.2+1))

def controlData (z : Config) : Control.Data :=
  (firstData z, Auxiliary.search (firstData z))

def rearrange (v : ℕ) (xs us ys : List ℕ) : Product.Tables :=
  (Reorder.block v 0 xs, Reorder.block v 0 us, Reorder.block v (v+1) us, Reorder.block v 0 ys)

def compute (z : Config) : Product.Tables :=
  if allowed z then
    let a := controlData z
    rearrange z.2.2 a.1.2 a.2 (Control.search a)
  else ([],[],[],[])

open Fast in
theorem fast_allowed : Fast (fun z : Config => decide (allowed z)) := by
  have p : Fast (fun z : Config => z.1) := fst
  have m := p.sub (constNat 1)
  apply ((prime.comp p).and (((fst.comp snd).eq zero).neg.and
    (((constNat 2).dvd m).and ((constNat 3).dvd m)))).congr
  intro z
  rw [Bool.eq_iff_iff]
  simp only [allowed, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]

open Fast in
theorem fast_firstData : Fast firstData :=
  id'.pair (Bases.fast.comp ((fst.pair (fst.comp snd)).pair (inc.comp (snd.comp snd))))

theorem fast_controlData : Fast controlData :=
  fast_firstData.pair (Auxiliary.fast.comp fast_firstData)

open Fast in
theorem fast_compute : Fast compute := by
  have v : Fast (fun z : Config => z.2.2) := snd.comp snd
  have a := fast_controlData
  have xs := snd.comp (fst.comp a)
  have us := snd.comp a
  have ys := Control.fast.comp a
  have left := Reorder.fast.comp (v.pair (zero.pair us))
  have right := Reorder.fast.comp (v.pair ((inc.comp v).pair us))
  have bases := Reorder.fast.comp (v.pair (zero.pair xs))
  have ctr := Reorder.fast.comp (v.pair (zero.pair ys))
  exact fast_allowed.cond (bases.pair (left.pair (right.pair ctr))) (nil.pair (nil.pair (nil.pair nil)))

variable {p v D : ℕ}

theorem firstData_eq [Fact p.Prime] (h : 3 ∣ p-1) :
    firstData (p,D,v) = Auxiliary.input v D
      (Cubic.scan (Tableau.elems p) (Units.coord (by decide) h).val D (v+1)).1 := by
  simp only [firstData, Auxiliary.input, Bases.spec h]

theorem rearrange_eq (v : ℕ) (xs us ys : List (ZMod p)) :
    rearrange v (xs.map ZMod.val) (us.map ZMod.val) (ys.map ZMod.val) =
      Product.tables (⟨Ordered.lookup (finSuccEquiv v).symm xs,
        Ordered.lookup (Roots.Parameters.slots v).symm us,
        Ordered.lookup (finSuccEquiv v).symm ys⟩ : Sites v (ZMod p)) := by
  rw [rearrange, Reorder.bases, Reorder.left, Reorder.right, Reorder.bases]
  rfl

theorem computed [Fact p.Prime] [NeZero D] (h₂ : 2 ∣ p-1) (h₃ : 3 ∣ p-1) :
    let a := controlData (p,D,v)
    rearrange v a.1.2 a.2 (Control.search a) =
      Product.tables (Sites.compute v D (Tableau.elems p) (Units.root p D)
        (Units.coord (by decide) h₂) (Units.coord (by decide) h₃)) := by
  let xs := (Cubic.scan (Tableau.elems p) (Units.coord (by decide) h₃).val D (v+1)).1
  let us := (Elimination.select (Tableau.elems p)
    (Scan.preferred (Roots.firstClass (Units.coord (by decide) h₃))
      (Roots.testOf D (Auxiliary.bases v xs) (Units.coord (by decide) h₂)
        (Units.coord (by decide) h₃) (Tableau.elems p)) (2*(v+1)) (Tableau.elems p)).1)
  have e : controlData (p,D,v) = Control.input v D xs us := by
    rw [controlData, firstData_eq h₃, Auxiliary.spec h₂ h₃]
    rfl
  dsimp only
  rw [e, Control.spec xs us h₂ v]
  exact rearrange_eq v xs us _

theorem compute_eq (z : Config) : compute z = sites z := by
  obtain ⟨p,D,v⟩ := z
  by_cases h : p.Prime ∧ D ≠ 0 ∧ 2 ∣ p-1 ∧ 3 ∣ p-1
  · have : Fact p.Prime := ⟨h.1⟩
    have : NeZero D := ⟨h.2.1⟩
    simp only [compute, allowed, ite_eq_left h, sites, dite_eq_left h]
    exact computed h.2.2.1 h.2.2.2
  · simp only [compute, allowed, ite_eq_right h, sites, dite_eq_right h]

theorem fast_sites : Fast sites := fast_compute.congr compute_eq

end Andreev.BitProgram.Forward
