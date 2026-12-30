import MemoryProbeSamplingLower
import MemoryProbeParity

/-!
# Weak sign reports with zero conditional means

*When can one network certify a memory law for all networks?*, page 23.
Condition on the first sign movie. The second reports are a mixture of
independent bits with conditional means `η * f x i`. The latent signs may be
dependent. Their one-coordinate means vanish. Taking two independent latent
draws turns the shifted chi-square divergence into an average product. Its
linear term in `η²` then vanishes.
-/

noncomputable section

namespace MemoryProbe.Sampling

open Finset Real

variable {A I D : Type} {δ η : ℝ}

/-- First-order expansion with a uniform quadratic remainder. -/
private theorem product_bound (t : I → ℝ) (s : Finset I)
    (ht : ∀ i, |t i| ≤ δ) (hδ : 0 ≤ δ) (h1 : δ ≤ 1) :
    |(∏ i ∈ s, (1 + t i)) - 1| ≤ (2^s.card - 1) * δ ∧
    (∏ i ∈ s, (1 + t i)) ≤ 1 + (∑ i ∈ s, t i) + 2^s.card * δ^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sq_nonneg]
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, card_insert_of_notMem hi, pow_succ]
    let a := ∏ j ∈ s, (1 + t j)
    have hmul : |t i * (a - 1)| ≤ δ * ((2^s.card - 1) * δ) := by
      rw [abs_mul]
      exact mul_le_mul (ht i) ih.1 (abs_nonneg _) hδ
    constructor
    · have hfac : |1 + t i| ≤ 2 :=
        (abs_add_le _ _).trans (by rw [abs_one]; linarith [ht i])
      have e : (1 + t i) * a - 1 = (1 + t i) * (a - 1) + t i := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      refine (add_le_add (mul_le_mul hfac ih.1 (abs_nonneg _) (by norm_num)) (ht i)).trans ?_
      exact le_of_eq (by ring)
    · have b := (le_abs_self _).trans hmul
      unfold a at b
      linarith [ih.2, sq_nonneg δ]

def bitMass (b : ℝ) (v : Bool) : ℝ := if v then (1 - b) / 2 else (1 + b) / 2

def noiseWord [Fintype I] (η : ℝ) (f : I → ℝ) (v : I → Bool) : ℝ :=
  ∏ i, bitMass (η * f i) (v i)

def mixture [Fintype I] [Fintype A] (η : ℝ) (w : A → ℝ) (f : A → I → ℝ) (v : I → Bool) : ℝ :=
  ∑ x, w x * noiseWord η (f x) v

def uniformWord [Fintype I] (_v : I → Bool) : ℝ := ∏ _i : I, (1 / 2 : ℝ)

variable [Fintype I] [DecidableEq I] [Fintype A] {f : A → I → ℝ} {w : A → ℝ}

theorem mixture_law (hw : Law w) (hf : ∀ x i, |f x i| ≤ 1) (hη : |η| ≤ 1) :
    Law (mixture η w f) := by
  constructor
  · intro v
    refine sum_nonneg fun x _ => mul_nonneg (hw.nonneg x) (prod_nonneg fun i _ => ?_)
    have hb : |η * f x i| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul hη (hf x i) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    unfold bitMass
    split <;> linarith [(abs_le.mp hb).1, (abs_le.mp hb).2]
  · have one (x : A) : ∑ v, noiseWord η (f x) v = 1 := by
      have ht (i : I) : ∑ b, bitMass (η * f x i) b = 1 := by simp [bitMass]; ring
      unfold noiseWord
      rw [← Fintype.prod_sum (fun (i : I) (b : Bool) => bitMass (η * f x i) b)]
      simp only [ht, prod_const_one]
    unfold mixture
    rw [sum_comm]
    simp only [← mul_sum, one, mul_one, hw.total]

theorem uniformWord_law : Law (uniformWord (I := I)) := by
  constructor
  · exact fun _ => prod_nonneg fun _ _ => by norm_num
  · unfold uniformWord
    rw [← Fintype.prod_sum (fun (_ : I) (_ : Bool) => (1 / 2 : ℝ))]
    norm_num

private theorem pair_sum (η : ℝ) (f g : I → ℝ) :
    ∑ v, noiseWord η f v * noiseWord η g v / uniformWord v =
    ∏ i, (1 + η^2 * f i * g i) := by
  simp only [noiseWord, uniformWord, ← prod_mul_distrib, ← prod_div_distrib]
  rw [← Fintype.prod_sum (fun (i : I) (b : Bool) =>
    bitMass (η * f i) b * bitMass (η * g i) b / (1 / 2))]
  refine prod_congr rfl fun i _ => ?_
  simp [bitMass]
  ring


private theorem second_moment (η : ℝ) (w : A → ℝ) (f : A → I → ℝ) :
    ∑ v, mixture η w f v ^ 2 / uniformWord v =
    ∑ x, w x * ∑ z, w z * ∏ i, (1 + η^2 * f x i * f z i) := by
  have term (v : I → Bool) : mixture η w f v ^ 2 / uniformWord v =
      ∑ x, ∑ z, w x * (w z * (noiseWord η (f x) v * noiseWord η (f z) v / uniformWord v)) := by
    unfold mixture
    rw [sq, sum_mul, sum_div]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, sum_div]
    refine sum_congr rfl fun z _ => ?_
    ring
  simp only [term]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp only [← mul_sum, pair_sum]

omit [DecidableEq I] in
private theorem average_bound (hw : Law w) (hf : ∀ x i, |f x i| ≤ 1) (hη : |η| ≤ 1)
    (hz : ∀ i, ∑ z, w z * f z i = 0) (x : A) :
    ∑ z, w z * ∏ i, (1 + η^2 * f x i * f z i) ≤ 1 + 2^Fintype.card I * η^4 := by
  have h1 : η^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg η) hη 2
  have hprod (z : A) (i : I) : |η^2 * f x i * f z i| ≤ η^2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ η ^ 2 * 1 * 1 := mul_le_mul
        (mul_le_mul_of_nonneg_left (hf x i) (sq_nonneg _)) (hf z i)
        (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have linear : ∑ z, w z * ∑ i, η^2 * f x i * f z i = 0 := by
    simp only [mul_sum, mul_left_comm (w _) (η^2 * f x _)]
    rw [sum_comm]
    simp only [← mul_sum, hz, mul_zero, sum_const_zero]
  calc
    _ ≤ ∑ z, w z * (1 + (∑ i, η^2 * f x i * f z i) + 2^Fintype.card I * (η^2)^2) := by
      refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (hw.nonneg z)
      exact (product_bound _ univ (hprod z) (sq_nonneg _) h1).2
    _ = _ := by
      simp only [mul_add, mul_one, sum_add_distrib, linear, ← sum_mul, hw.total]
      ring

omit [DecidableEq I] in
theorem mixture_dominated (η : ℝ) (w : A → ℝ) (f : A → I → ℝ) :
    Dominated (mixture η w f) uniformWord := by
  intro v hv
  have hp : 0 < uniformWord v := prod_pos fun _ _ => by norm_num
  exact (hp.ne' hv).elim

/-- Zero means of the individual signs suffice. No independence of the
latent signs is assumed. The divergence is quartic in the sensor bias. -/
theorem mixture_divergence (hw : Law w) (hf : ∀ x i, |f x i| ≤ 1) (hη : |η| ≤ 1)
    (hz : ∀ i, ∑ z, w z * f z i = 0) :
    chiSquare (mixture η w f) uniformWord ≤ 2^Fintype.card I * η^4 := by
  apply le_of_add_le_add_left (a := 1)
  rw [chiSquare_shift uniformWord_law (mixture_law hw hf hη) (mixture_dominated _ _ _),
    second_moment]
  calc
    _ ≤ ∑ x, w x * (1 + 2^Fintype.card I * η^4) := sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (average_bound hw hf hη hz x) (hw.nonneg x)
    _ = _ := by rw [← sum_mul, hw.total, one_mul]


/-- A measure-preserving flip of the latent configuration that negates one
sign gives exactly the first-moment hypothesis. The flip may depend on the slot. -/
theorem mean_of_flip (w g : A → ℝ) (e : Equiv.Perm A)
    (hw : ∀ x, w (e x) = w x) (hg : ∀ x, g (e x) = -g x) :
    ∑ x, w x * g x = 0 := by
  have he := Equiv.sum_comp e (fun x => w x * g x)
  simp only [hw, hg, mul_neg, sum_neg_distrib] at he
  linarith

variable {U : Type} [Fintype D] [Fintype U] {r : D → ℝ}

/-- The first movie has fixed law `r`. The second is drawn from a conditional law. -/
def jointMovie (r : D → ℝ) (p : D → U → ℝ) (x : D × U) : ℝ := r x.1 * p x.1 x.2

theorem jointMovie_law (hr : Law r) {p : D → U → ℝ} (hp : ∀ d, Law (p d)) :
    Law (jointMovie r p) := by
  refine ⟨fun x => mul_nonneg (hr.nonneg _) ((hp _).nonneg _), ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [jointMovie, ← mul_sum, fun d => (hp d).total, mul_one, hr.total]

theorem jointMovie_chiSquare (r : D → ℝ) (p q : D → U → ℝ) :
    chiSquare (jointMovie r q) (jointMovie r p) = ∑ d, r d * chiSquare (q d) (p d) := by
  rw [chiSquare, Fintype.sum_prod_type]
  refine sum_congr rfl fun d _ => ?_
  rw [chiSquare, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [jointMovie, ← mul_sub, mul_pow]
  by_cases h : r d = 0
  · simp [h]
  rw [sq (r d), mul_assoc, mul_div_mul_left _ _ h, mul_div_assoc]

/-- Joint chi-square bound conditioned on the entire first movie.
It applies even if some first movies have probability zero. -/
theorem joint_divergence (hr : Law r) {W : D → A → ℝ} {F : D → A → I → ℝ}
    (hw : ∀ d, Law (W d)) (hf : ∀ d x i, |F d x i| ≤ 1) (hη : |η| ≤ 1)
    (hz : ∀ d i, ∑ z, W d z * F d z i = 0) :
    chiSquare (jointMovie r (fun d => mixture η (W d) (F d)))
      (jointMovie r (fun _ => uniformWord)) ≤ 2^Fintype.card I * η^4 := by
  rw [jointMovie_chiSquare]
  calc
    _ ≤ ∑ d, r d * (2^Fintype.card I * η^4) := sum_le_sum fun d _ =>
      mul_le_mul_of_nonneg_left (mixture_divergence (hw d) (hf d) hη (hz d)) (hr.nonneg d)
    _ = _ := by rw [← sum_mul, hr.total, one_mul]

/-- The three-frame statistical lower bound on page 23. Given the first-sign
movie `d`, a latent draw has law `W d` and the conditional sign vector is
`F d x`. Every first moment vanishes under the specified coordinate flip. -/
theorem sign_samples_necessary {m N : ℕ} (hr : Law r)
    {W : D → A → ℝ} {F : D → A → Fin (3*m) → ℝ}
    (hw : ∀ d, Law (W d)) (hf : ∀ d x i, |F d x i| ≤ 1) (hη : |η| ≤ 1)
    (flip : ∀ d i, ∃ e : Equiv.Perm A, (∀ x, W d (e x) = W d x) ∧
      ∀ x, F d (e x) i = -F d x i)
    {α : ℝ} (ha : α < 1 / 2)
    {reject : (Fin N → D × (Fin (3*m) → Bool)) → ℝ}
    (test : ErrorsAtMost (iid (jointMovie r (fun _ => uniformWord)))
        (iid (jointMovie r (fun d => mixture η (W d) (F d)))) reject α) :
    log (1 + 4 * (1 - 2 * α)^2) ≤ N * (2^(3*m) * η^4) := by
  have hz (d : D) (i : Fin (3*m)) : ∑ z, W d z * F d z i = 0 := by
    obtain ⟨e, he, hj⟩ := flip d i
    exact mean_of_flip (W d) (fun x => F d x i) e he hj
  apply samples_necessary (jointMovie_law hr (fun _ => uniformWord_law))
    (jointMovie_law hr (fun d => mixture_law (hw d) (hf d) hη)) _ _ ha test
  · intro x hx
    rcases mul_eq_zero.mp hx with h0 | h0
    · exact mul_eq_zero.mpr (.inl h0)
    · exact mul_eq_zero.mpr (.inr (mixture_dominated _ _ _ _ h0))
  · simpa only [Fintype.card_fin] using joint_divergence hr hw hf hη hz

end MemoryProbe.Sampling

namespace MemoryProbe.Sampling

open Finset Parity

/-! ## The four-state sensor with joint refresh of the two coordinates -/

abbrev Triple := State × State × State

def step (ρ : ℝ) (x y : State) : ℝ :=
  (if x = y then ρ else 0) + (1 - ρ) / 4

def tripleMass (ρ : ℝ) (x : Triple) : ℝ :=
  (1 / 4) * (step ρ x.1 x.2.1 * step ρ x.2.1 x.2.2)

private theorem tripleSum (ρ : ℝ) : ∑ x, tripleMass ρ x = 1 := by
  have one (a : State) : ∑ b, step ρ a b = 1 := by
    simp [step, sum_add_distrib, State, Fintype.card_prod]
    ring
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type (α₁ := State) (α₂ := State), tripleMass,
    ← mul_sum, one, mul_one]
  norm_num [State, Fintype.card_prod]

variable {V : Type} [Fintype V] [DecidableEq V] {ρ : V → ℝ} {m : ℕ}

def historyLaw (ρ : V → ℝ) (x : V → Triple) : ℝ := ∏ v, tripleMass (ρ v) (x v)

private theorem history_law (hr : ∀ v, 0 ≤ ρ v ∧ ρ v ≤ 1) : Law (historyLaw ρ) := by
  have step0 (v : V) (x y : State) : 0 ≤ step (ρ v) x y := by
    unfold step
    refine add_nonneg ?_ (div_nonneg (sub_nonneg.mpr (hr v).2) (by norm_num))
    split
    · exact (hr v).1
    · exact le_rfl
  constructor
  · intro x
    exact prod_nonneg fun v _ => mul_nonneg (by norm_num) (mul_nonneg (step0 v _ _) (step0 v _ _))
  · unfold historyLaw
    rw [← Fintype.prod_sum (fun (v : V) (x : Triple) => tripleMass (ρ v) x)]
    simp [tripleSum]

def flipState (z : State) : State := (z.1, !z.2)

def flipTriple (t : Triple) : Triple := (flipState t.1, flipState t.2.1, flipState t.2.2)

private theorem flip_twice (t : Triple) : flipTriple (flipTriple t) = t := by
  simp [flipTriple, flipState]

def flipSite (v : V) : Equiv.Perm (V → Triple) where
  toFun x i := if i = v then flipTriple (x i) else x i
  invFun x i := if i = v then flipTriple (x i) else x i
  left_inv x := by funext i; by_cases h : i = v <;> simp [h, flip_twice]
  right_inv x := by funext i; by_cases h : i = v <;> simp [h, flip_twice]

omit [Fintype V] in
private theorem site_flip (x : V → Triple) (v i : V) :
    flipSite v x i = if i = v then flipTriple (x i) else x i := rfl

private theorem flip_weight (ρ : V → ℝ) (v : V) (x : V → Triple) :
    historyLaw ρ (flipSite v x) = historyLaw ρ x := by
  have step_flip (a b : State) (t : ℝ) : step t (flipState a) (flipState b) = step t a b := by
    have eq : ∀ i j, flipState i = flipState j ↔ i = j := by decide
    simp [step, eq]
  refine prod_congr rfl fun i _ => ?_
  rw [site_flip]
  split
  · simp only [tripleMass, flipTriple, step_flip]
  · rfl

def atTime (t : Fin 3) (x : Triple) : State :=
  if t = 0 then x.1 else if t = 1 then x.2.1 else x.2.2

private theorem at_flip (t : Fin 3) (x : Triple) :
    atTime t (flipTriple x) = flipState (atTime t x) := by
  unfold atTime
  split
  · rfl
  split <;> rfl

/-- Each slot specifies a source, a target and a time. Any ordering and
orientation are allowed. -/
abbrev Slots (V : Type) (m : ℕ) := Fin (3*m) → V × V × Fin 3

def first (s : Slots V m) (x : V → Triple) (i : Fin (3*m)) : Bool :=
  (atTime (s i).2.2 (x (s i).1)).1 ^^ (atTime (s i).2.2 (x (s i).2.1)).1

def signal (s : Slots V m) (x : V → Triple) (i : Fin (3*m)) : ℝ :=
  let a := atTime (s i).2.2 (x (s i).1)
  let b := atTime (s i).2.2 (x (s i).2.1)
  sgn (a.1 ^^ a.2 ^^ b.2)

omit [Fintype V] in
private theorem first_flip (s : Slots V m) (v : V) (x : V → Triple) :
    first s (flipSite v x) = first s x := by
  have eq (a : V) (t : Fin 3) : (atTime t (flipSite v x a)).1 = (atTime t (x a)).1 := by
    rw [site_flip]
    split
    · rw [at_flip]; rfl
    · rfl
  funext i
  rw [first, first, eq, eq]

omit [Fintype V] in
private theorem signal_flip (s : Slots V m) (i : Fin (3*m))
    (hne : (s i).1 ≠ (s i).2.1) (x : V → Triple) :
    signal s (flipSite (s i).1 x) i = -signal s x i := by
  have bit (a b c : Bool) : sgn (a ^^ (!b) ^^ c) = -sgn (a ^^ b ^^ c) := by
    cases a <;> cases b <;> cases c <;> simp [sgn]
  simp only [signal, site_flip, ite_true, ite_eq_right hne.symm, at_flip, flipState, bit]


abbrev Signs (m : ℕ) := Fin (3*m) → Bool

def firstLaw (s : Slots V m) (ρ : V → ℝ) (d : Signs m) : ℝ :=
  ∑ x, if first s x = d then historyLaw ρ x else 0

private theorem first_law (s : Slots V m) (hr : ∀ v, 0 ≤ ρ v ∧ ρ v ≤ 1) :
    Law (firstLaw s ρ) := by
  constructor
  · intro d
    refine sum_nonneg fun x _ => ?_
    split
    · exact (history_law hr).nonneg x
    · exact le_rfl
  · unfold firstLaw
    rw [sum_comm]
    simp only [Fintype.sum_ite_eq, (history_law hr).total]

open Classical in
/-- The prior itself is used on null conditioning events. -/
def posterior (s : Slots V m) (ρ : V → ℝ) (d : Signs m) (x : V → Triple) : ℝ :=
  if firstLaw s ρ d = 0 then historyLaw ρ x
  else (if first s x = d then historyLaw ρ x else 0) / firstLaw s ρ d

private theorem posterior_law (s : Slots V m) (hr : ∀ v, 0 ≤ ρ v ∧ ρ v ≤ 1) (d : Signs m) :
    Law (posterior s ρ d) := by
  constructor
  · intro x
    unfold posterior
    split
    · exact (history_law hr).nonneg x
    refine div_nonneg ?_ ((first_law s hr).nonneg d)
    split
    · exact (history_law hr).nonneg x
    · exact le_rfl
  · by_cases h : firstLaw s ρ d = 0
    · simp only [posterior, ite_eq_left h, (history_law hr).total]
    · simp only [posterior, ite_eq_right h, ← sum_div]
      exact div_self h

/-- Reporting the two coordinates of equation (9) is equivalent to keeping
the first movie and drawing the second through these biased bit masses. -/
theorem conditional_bit (η : ℝ) (a b : State) (v : Bool) :
    channel η a b (a.1 ^^ b.1, v) = bitMass (η * sgn (a.1 ^^ a.2 ^^ b.2)) v := by
  simp only [channel, ite_true, noise, sgn_xor]
  cases v <;> simp [bitMass, sgn, sub_eq_add_neg]

/-- A three-frame experiment on any loopless probe, allowing a different
retention probability per vertex. -/
def movie (s : Slots V m) (ρ : V → ℝ) (η : ℝ) : Signs m × Signs m → ℝ :=
  jointMovie (firstLaw s ρ) (fun d => mixture η (posterior s ρ d) (signal s))

private theorem movie_zero (s : Slots V m) (hr : ∀ v, 0 ≤ ρ v ∧ ρ v ≤ 1) :
    movie s ρ 0 = jointMovie (firstLaw s ρ) (fun _ => uniformWord) := by
  have one (x : V → Triple) (v : Signs m) : noiseWord 0 (signal s x) v = uniformWord v := by
    refine prod_congr rfl fun i _ => ?_
    simp [bitMass]
  funext u
  simp only [movie, jointMovie, mixture, one, ← sum_mul, (posterior_law s hr _).total, one_mul]

/-- Every slot's source flip preserves the first movie and its conditional
history law, even though the two hidden bits refresh together. Thus the
one-movie quartic bound and product experiment apply directly to (9). -/
theorem movie_samples_necessary {η α : ℝ} {N : ℕ} (s : Slots V m)
    (loop : ∀ i, (s i).1 ≠ (s i).2.1) (hr : ∀ v, 0 ≤ ρ v ∧ ρ v ≤ 1)
    (hη : |η| ≤ 1) (ha : α < 1 / 2)
    {reject : (Fin N → Signs m × Signs m) → ℝ}
    (test : ErrorsAtMost (iid (movie s ρ 0)) (iid (movie s ρ η)) reject α) :
    Real.log (1 + 4 * (1 - 2 * α)^2) ≤ N * (2^(3*m) * η^4) := by
  rw [movie_zero s hr] at test
  apply sign_samples_necessary (F := fun _ => signal s) (first_law s hr)
    (posterior_law s hr) _ hη _ ha test
  · intro d x i
    simp only [signal, sgn]
    split <;> norm_num
  · intro d i
    refine ⟨flipSite (s i).1, ?_, signal_flip s i (loop i)⟩
    intro x
    simp only [posterior, flip_weight, first_flip]

end MemoryProbe.Sampling

namespace MemoryProbe.Sampling

open Finset Parity

variable {V : Type} [Fintype V] [DecidableEq V] {ρ : V → ℝ} {m : ℕ}

private theorem posterior_factor (s : Slots V m) (hr : ∀ v, 0 ≤ ρ v ∧ ρ v ≤ 1)
    (d : Signs m) (x : V → Triple) :
    firstLaw s ρ d * posterior s ρ d x = if first s x = d then historyLaw ρ x else 0 := by
  by_cases h : firstLaw s ρ d = 0
  · rw [h, zero_mul]
    have hn (z : V → Triple) : 0 ≤ if first s z = d then historyLaw ρ z else 0 := by
      split
      · exact (history_law hr).nonneg z
      · exact le_rfl
    exact ((sum_eq_zero_iff_of_nonneg fun z _ => hn z).mp h x (mem_univ _)).symm
  · rw [posterior, ite_eq_right h, mul_div_cancel₀ _ h]

/-- Expanding the conditional construction gives the joint law from independent
site histories and fresh applications of the original sensor at every slot. -/
theorem movie_formula (s : Slots V m) (hr : ∀ v, 0 ≤ ρ v ∧ ρ v ≤ 1)
    (η : ℝ) (d b : Signs m) :
    movie s ρ η (d,b) = ∑ x, historyLaw ρ x *
      ∏ i, channel η (atTime (s i).2.2 (x (s i).1))
        (atTime (s i).2.2 (x (s i).2.1)) (d i, b i) := by
  simp only [movie, jointMovie, mixture, mul_sum, ← mul_assoc, posterior_factor s hr]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : first s x = d
  · rw [ite_eq_left h]
    apply congrArg (historyLaw ρ x * ·)
    refine prod_congr rfl fun i _ => ?_
    rw [← congrFun h i, first, conditional_bit]
    rfl
  · obtain ⟨i, hi⟩ : ∃ i, first s x i ≠ d i := by
      by_contra! hh
      exact h (funext hh)
    rw [ite_eq_right h, zero_mul, prod_eq_zero (mem_univ i), mul_zero]
    exact ite_eq_right (Ne.symm hi)

/-- Equation (9), page 23. The first-sign law is unchanged and any single
second sign has zero conditional mean by negating one site's full history. -/
theorem movie_divergence {η : ℝ} (s : Slots V m)
    (loop : ∀ i, (s i).1 ≠ (s i).2.1) (hr : ∀ v, 0 ≤ ρ v ∧ ρ v ≤ 1)
    (hη : |η| ≤ 1) :
    chiSquare (movie s ρ η) (movie s ρ 0) ≤ 2^(3*m) * η^4 := by
  rw [movie_zero s hr]
  have hf (d : Signs m) (x : V → Triple) (i : Fin (3*m)) :
      |(fun _ : Signs m => signal s) d x i| ≤ 1 := by
    simp only [signal, sgn]
    split <;> norm_num
  have hz (d : Signs m) (i : Fin (3*m)) : ∑ x, posterior s ρ d x * signal s x i = 0 := by
    apply mean_of_flip (posterior s ρ d) (fun x => signal s x i) (flipSite (s i).1)
    · intro x
      simp only [posterior, flip_weight, first_flip]
    exact signal_flip s i (loop i)
  simpa only [movie, Fintype.card_fin] using
    joint_divergence (F := fun _ => signal s) (first_law s hr) (posterior_law s hr) hf hη hz

end MemoryProbe.Sampling
