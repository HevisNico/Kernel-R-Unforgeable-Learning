module

public import TriSumRate
public import TriSumFibre
public import TriSumTail
public import MajorityTransfer

/-! Theorem A's random-host conclusion from correlation and routing.
The routing input is stated separately from the analytic input. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.TriSum
open Real Filter
open scoped BigOperators Topology

abbrev width (d : ℕ) := 32*d^2
abbrev Bits (d : ℕ) := Input (d-1) (width d)
abbrev Index (d : ℕ) := Option (Fin (d-1)) × Fin (2*width d+1)

def read (d : ℕ) (i : Index d) (x : Bits d) :=
  match i.1 with
  | none => x.1 i.2
  | some j => x.2 j i.2

def hard (d : ℕ) : Bits d → Bool := xorMaj (d-1) (width d)

/-- External correlation estimate, only on the disjoint-majority inputs
used by Theorem A. -/
def Correlation : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ P, Poly (read d) d P →
    |𝔼 x, phase (hard d x) (P x)| ≤ (1/2:ℝ)^d

variable {n d : ℕ}

def Routes (H : Host n (2*n)) (d : ℕ) (mass : ℝ) :=
  ∀ pin : Pin n, ∃ (B : Finset (Fin (2*n))) (rows : List (Fin (2*n)))
    (e : Fin (2*n) → Bits d → Equiv.Perm (Seed n))
    (bad : Fin (2*n) → Seed n → Bool),
    B.card ≤ n / scale^2 ∧ rows.length ≤ 2*n ∧
    (∀ i, i ∈ B ∨ i ∈ rows) ∧ (∀ i ∈ rows, free pin (H i 0)) ∧
    (∀ i ∈ rows, projects H pin i (read d) (hard d) (e i) (bad i)) ∧
    (rows.map fun i => 𝔼 s, bit (bad i s)).sum ≤ mass

/-- All tests may depend on the public host and on the chosen pin. -/
def Fools (H : Host n (2*n)) (d : ℕ) (δ : ℝ) :=
  ∀ (pin : Pin n) (T : Seed (2*n) → Bool), Poly coord d T →
    |law (generator H pin) T - uniform T| ≤ δ

private theorem sum_bound {J : Type} (rows : List J) (c : ℝ) (g : J → ℝ) :
    (rows.map fun i => c + g i).sum = rows.length*c + (rows.map g).sum := by
  induction rows with
  | nil => simp
  | cons i rows ih =>
    rw [List.map_cons, List.sum_cons, ih,List.length_cons,List.map_cons,List.sum_cons]
    push_cast
    ring

theorem finite_A (cor : Correlation) (hd : 2 ≤ d) {H : Host n (2*n)}
    (clear : Clear H (n / scale^2)) {b : ℝ} (routes : Routes H d b) :
    Fools H d (2*n*(1/2:ℝ)^d + b) := by
  intro pin T ht
  obtain ⟨B,rows,e,bad,hb,len,cov,fr,pr,err⟩ := routes pin
  have g := finite_bound H pin clear B hb rows cov fr (read d) (hard d)
    (xorMaj_balanced _ _) e bad pr (by positivity) (cor d hd) T ht
  refine g.trans ?_
  rw [sum_bound rows _ (fun i => 𝔼 s, bit (bad i s))]
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast len) (by positivity)) err

def miss (η : ℝ) (n : ℕ) :=
  𝔼 H : Host n (2*n), flag (¬ Fools H (degree η n) (target η n))

def losses (η : ℝ) (n : ℕ) (b : Host n (2*n) → ℝ) :=
  𝔼 H, flag (¬ Routes H (degree η n) (b H))

/-- Deterministic decomposition before averaging. A single budget b
covers every possible pin on a given host. -/
private theorem pointwise (η : ℝ) (hd : 2 ≤ degree η n) (cor : Correlation)
    (rate : (2*n:ℝ)*(1/2)^degree η n ≤ target η n/2)
    (H : Host n (2*n)) (b : ℝ) (hn : 0 ≤ b) :
    flag (¬ Fools H (degree η n) (target η n)) ≤
      flag (¬ Clear H (n / scale^2)) + flag (¬ Routes H (degree η n) b) +
        (2/target η n)*b := by
  have hp := target_pos η n
  have x := flag_nonneg (¬ Clear H (n / scale^2))
  have y := flag_nonneg (¬ Routes H (degree η n) b)
  have z : 0 ≤ (2/target η n)*b := by positivity
  have one : flag (¬ Fools H (degree η n) (target η n)) ≤ 1 := by
    unfold flag; split <;> norm_num
  by_cases hc : Clear H (n / scale^2)
  · by_cases hr : Routes H (degree η n) b
    · by_cases small : b ≤ target η n/2
      · have ok : Fools H (degree η n) (target η n) :=
          fun pin T t => (finite_A cor hd hc hr pin T t).trans (by linarith)
        rw [show flag (¬ Fools H (degree η n) (target η n)) = 0 by simp [flag,ok]]
        linarith
      have h : 1 ≤ (2/target η n)*b := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hp]
        linarith
      linarith
    rw [show flag (¬ Routes H (degree η n) b) = 1 by simp [flag,hr]]
    linarith
  rw [show flag (¬ Clear H (n / scale^2)) = 1 by simp [flag,hc]]
  linarith


/-- Probabilistic routing input. Exceptional sets, maps and reservations
may depend on the host. A common mass controls all pins, including none. -/
structure Routing (η : ℝ) where
  mass : ∀ n : ℕ, Host n (2*n) → ℝ
  nonneg : ∀ n H, 0 ≤ mass n H
  rare : Tendsto (fun n => losses η n (mass n)) atTop (𝓝 0)
  mean : ∀ᶠ n : ℕ in atTop, ∃ h t : ℕ, 10000 ≤ h ∧ 10000*t ≤ h ∧ log n ≤ 1024*h ∧
    (𝔼 H, mass n H) ≤ (n:ℝ)^3 * failure h t

/-- The random-host assertion of A, conditional on the two inputs above,
with γ = η/2. No independence of the errors at different roots is used. -/
theorem random_of_routing {η : ℝ} (pos : 0 < η) (small : η ≤ 1/4096000)
    (cor : Correlation) (R : Routing η) : Tendsto (miss η) atTop (𝓝 0) := by
  have decay := (tendsto_const_div_atTop_nhds_zero_nat (2*(scale:ℝ)^3)).add
    R.rare |>.add (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
  rw [zero_add,zero_add] at decay
  have hd : Tendsto (fun n : ℕ => (n:ℝ)^η) atTop atTop :=
    (tendsto_rpow_atTop pos).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds decay ?_ ?_
  · exact Eventually.of_forall fun _ => Finset.expect_nonneg fun _ _ => flag_nonneg _
  filter_upwards [eventually_ge_atTop 10, hybrid_rate pos, tree_rate pos small, R.mean,
    hd.eventually (eventually_ge_atTop 2)] with n hn hy tr hm hd'
  have deg : 2 ≤ degree η n := Nat.le_floor (by simpa using hd')
  obtain ⟨h,t,hh,ht,hr,avg⟩ := hm
  refine (Finset.expect_le_expect (s := Finset.univ)
    (fun H _ => pointwise η deg cor hy H (R.mass n H) (R.nonneg n H))).trans ?_
  rw [Finset.expect_add_distrib, Finset.expect_add_distrib, ← Finset.mul_expect]
  refine add_le_add (add_le_add (clear_risk hn (Nat.mul_div_le n _)) le_rfl) ?_
  refine (mul_le_mul_of_nonneg_left avg (div_nonneg (by norm_num) (target_pos _ _).le)).trans ?_
  exact le_trans (le_of_eq (by ring)) (tr h t hh ht hr)

end GrowingDegree.TriSum
