import IrrevCapPredBound
import IrrevObserverMain

/-! # The prediction lower bound with all movable-sensor laws

`capacity.tex`, after (16): "This holds even with access to all the movable-sensor laws", and
Theorem 1: "The same prediction costs hold if the learner receives all movable-sensor laws."

The stronger experiment supplies the laws of all records obtained by reading at most `k`
distinct sites per frame of a stationary movie, adaptively and with private coins
(`Irrev.Observer`: `RandObserver`, `Budget`). Here states are `Cfg V = V → ZMod 2` and masks act
by addition, as in the observer part.

## Main results
* `SensorExp V k` and `sensorData k P`: every budget-`k` movable-sensor experiment and its output
  law on the stationary movie of `P` started from the uniform law.
* `sensorData_eq_fresh`: a kernel with `k`-wise fresh outputs gives the sensor data of fresh noise.
* `sensorData_maskCfg`: masks `P^z(y | x) = P(y - z | x)` do not change the sensor data.
* `le_sensorRisk_of_masks` and `sensorRisk_ge_eq16`: the translation bound and eq. (16) for the
  risk (3) with the sensor data in place of the panels.
* `sensorRiskAt` and `sensorRiskAt_ge_eq16`: the same for classes of systems (kernel, stationary
  law), the movie starting from the stationary law.
-/

noncomputable section

namespace Irrev.Cap

open Finset Predict Irrev.Observer
open scoped ENNReal

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A movable-sensor experiment with budget `k`: an observer with private coins, reading at most
`k` distinct sites in each of the `t + 1` frames of a movie, adaptively. -/
structure SensorExp (V : Type) [Fintype V] [DecidableEq V] (k : ℕ) where
  /-- The movie has `t + 1` frames. -/
  t : ℕ
  /-- Private coins. -/
  Coin : Type
  [fintypeCoin : Fintype Coin]
  /-- Outputs. -/
  Out : Type
  [decOut : DecidableEq Out]
  /-- The observer. -/
  R : RandObserver Coin (Fin (t + 1) × V) Out
  /-- At most `k` distinct sites per frame along every path. -/
  budget : ∀ c, Budget k (R.tree c)

attribute [instance] SensorExp.fintypeCoin SensorExp.decOut

/-- All movable-sensor laws at budget `k` of the stationary movie of `P` (started from the
uniform law). -/
def sensorData (k : ℕ) (P : Cfg V → Cfg V → ℝ) : (E : SensorExp V k) → E.Out → ℝ :=
  fun E o => E.R.law movieAns (chainLaw (Observer.uniformLaw V) P E.t) o

/-- A kernel with `k`-wise fresh outputs has the sensor data of fresh noise ("coin records"). -/
theorem sensorData_eq_fresh {k : ℕ} {P : Cfg V → Cfg V → ℝ} (hP : KWiseFresh k P) :
    sensorData k P = sensorData k freshKernel := by
  funext E o
  exact movieRandLaw_chain_eq_fresh hP E.R E.budget o

/-- The mask `z` added to every output: `P^z(y | x) = P(y - z | x)`. -/
def maskCfg (z : Cfg V) (P : Cfg V → Cfg V → ℝ) : Cfg V → Cfg V → ℝ := fun x y => P x (y - z)

theorem kWiseFresh_maskCfg {k : ℕ} {P : Cfg V → Cfg V → ℝ} (hP : KWiseFresh k P) (z : Cfg V) :
    KWiseFresh k (maskCfg z P) := fun x => (hP x).comp_sub z

/-- Masks preserve the uniform stationary law. -/
theorem uniformStationary_maskCfg {P : Cfg V → Cfg V → ℝ} (hP : UniformStationary P)
    (z : Cfg V) : UniformStationary (maskCfg z P) := fun y => by
  simp only [maskCfg]
  rw [hP (y - z)]
  rfl

/-- Masks are invisible to all movable sensors. -/
theorem sensorData_maskCfg {k : ℕ} {P : Cfg V → Cfg V → ℝ} (hP : KWiseFresh k P) (z : Cfg V) :
    sensorData k (maskCfg z P) = sensorData k P := by
  rw [sensorData_eq_fresh (kWiseFresh_maskCfg hP z), sensorData_eq_fresh hP]

/-- The risk (3) for a class `C` of kernels on `Cfg V` (uniform stationary), when the learner
receives all movable-sensor laws at budget `k`. -/
def sensorRisk (α : ℝ≥0∞) (C : (Cfg V → Cfg V → ℝ) → Prop) (k : ℕ) : ℝ≥0∞ :=
  minimaxRisk α (Fintype.card V) C (fun P => P) (sensorData k)

theorem logb_card_cfg : Real.logb 2 (Fintype.card (Cfg V)) = Fintype.card V := by
  rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one]

/-- **The translation lower bound with all movable-sensor laws.** -/
theorem le_sensorRisk_of_masks {α : ℝ≥0∞} (hα : α ≠ 0) {C : (Cfg V → Cfg V → ℝ) → Prop}
    {k : ℕ} {P : Cfg V → Cfg V → ℝ} (hC : ∀ z, C (maskCfg z P)) (hP : KWiseFresh k P)
    (x : Cfg V) (hx : IsLaw (P x)) :
    ENNReal.ofReal (Fintype.card V - renyiEnt α (P x)) / Fintype.card V ≤ sensorRisk α C k := by
  have := le_minimaxRisk_of_translates hα (Fintype.card V) (C := C) (ker := fun P => P)
    (obs := sensorData k) (fun z => maskCfg z P) hC (d := sensorData k P)
    (fun z => sensorData_maskCfg hP z) x hx (regularFamily_sub (Cfg V)) (fun z => rfl)
  rwa [logb_card_cfg] at this

/-- **Eq. (16) with all movable-sensor laws.** -/
theorem sensorRisk_ge_eq16 [Nonempty V] {ι β Rst : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
    [DecidableEq β] [Fintype Rst] [DecidableEq Rst] {α : ℝ≥0∞} (hα : α ≠ 0)
    {C : (Cfg V → Cfg V → ℝ) → Prop} {k : ℕ} {P : Cfg V → Cfg V → ℝ}
    (hC : ∀ z, C (maskCfg z P)) (hP : KWiseFresh k P) (x : Cfg V)
    (e : Cfg V ≃ (Fin 3 → ι → ZMod 2) × (Rst → ZMod 2)) (A : Matrix ι β (ZMod 2)) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hx : P x = tripleLaw Rst (Matrix.noiseLaw A (Matrix.bernProd p)) ∘ e)
    {η : ℝ}
    (hd : (Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) : ℝ) ≤ η * Fintype.card ι) :
    ENNReal.ofReal (3 * Fintype.card ι / Fintype.card V * (capAlpha α p - η)) ≤
      sensorRisk α C k := by
  refine minimaxRisk_ge_eq16 hα Fintype.card_pos (fun z => maskCfg z P) hC
    (d := sensorData k P) (fun z => sensorData_maskCfg hP z) x (regularFamily_sub (Cfg V)) e A
    hp0 hp1 (fun z => ?_) hd
  show (fun y => P x (y - z)) = _
  rw [hx]
  rfl

/-! ### Systems with their stationary law -/

/-- All movable-sensor laws at budget `k` of the stationary movie of `P` started from its
stationary law `π`. -/
def sensorDataAt (k : ℕ) (P : Cfg V → Cfg V → ℝ) (π : Cfg V → ℝ) :
    (E : SensorExp V k) → E.Out → ℝ :=
  fun E o => E.R.law movieAns (chainLaw π P E.t) o

theorem sensorDataAt_uniformLaw (k : ℕ) (P : Cfg V → Cfg V → ℝ) :
    sensorDataAt k P (Observer.uniformLaw V) = sensorData k P :=
  rfl

/-- The risk (3) for a class `C` of systems (kernel, stationary law) on `Cfg V`, when the learner
receives all movable-sensor laws at budget `k` of the stationary movie. -/
def sensorRiskAt (α : ℝ≥0∞) (C : (Cfg V → Cfg V → ℝ) → (Cfg V → ℝ) → Prop) (k : ℕ) : ℝ≥0∞ :=
  minimaxRisk α (Fintype.card V) (fun s : (Cfg V → Cfg V → ℝ) × (Cfg V → ℝ) => C s.1 s.2)
    (fun s => s.1) (fun s => sensorDataAt k s.1 s.2)

/-- **Eq. (16) with all movable-sensor laws of the stationary movie**, for a class of systems
containing the masks of `P` with the uniform stationary law. -/
theorem sensorRiskAt_ge_eq16 [Nonempty V] {ι β Rst : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype β] [DecidableEq β] [Fintype Rst] [DecidableEq Rst] {α : ℝ≥0∞} (hα : α ≠ 0)
    {C : (Cfg V → Cfg V → ℝ) → (Cfg V → ℝ) → Prop} {k : ℕ} {P : Cfg V → Cfg V → ℝ}
    (hC : ∀ z, C (maskCfg z P) (Observer.uniformLaw V)) (hP : KWiseFresh k P) (x : Cfg V)
    (e : Cfg V ≃ (Fin 3 → ι → ZMod 2) × (Rst → ZMod 2)) (A : Matrix ι β (ZMod 2)) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hx : P x = tripleLaw Rst (Matrix.noiseLaw A (Matrix.bernProd p)) ∘ e) {η : ℝ}
    (hd : (Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) : ℝ) ≤ η * Fintype.card ι) :
    ENNReal.ofReal (3 * Fintype.card ι / Fintype.card V * (capAlpha α p - η)) ≤
      sensorRiskAt α C k := by
  refine minimaxRisk_ge_eq16 hα Fintype.card_pos (fun z => (maskCfg z P, Observer.uniformLaw V))
    hC (d := sensorData k P) (fun z => sensorData_maskCfg hP z) x (regularFamily_sub (Cfg V)) e A
    hp0 hp1 (fun z => ?_) hd
  show (fun y => P x (y - z)) = _
  rw [hx]
  rfl

end Irrev.Cap
