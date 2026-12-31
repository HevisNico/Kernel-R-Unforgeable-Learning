import MemoryProbeCertificate
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring

/-!
# Counting coarse words on two scrambled frames

*When can one network certify a memory law for all networks?*, Theorem 2, page 9.
For each track use equivalence classes of equal normalized covariance rows. A
class determined by all the other slots must be deterministic given the states.
Once the class masses pass the uniformity check, every supported likelihood is
the class count. The support size after any scramble and independent recodings
is the square of the one-frame support size. This gives a clock-free test for
the equality condition `Saturated`.
-/

noncomputable section

namespace MemoryProbe.Frames

open Finset Function Equiv

variable {V X Y Z : Type} {L : X → X → Y → ℝ} {D : X → X → Z}
    {π : X → ℝ} {μ : Y → ℝ} {c : Y → Z}

/-! ## Detect equal likelihoods in the normalized covariance -/

section Gram

variable [Fintype X]

/-- Covariance divided by the row marginal, before any letter permutations.
The positive scalar `r` is the product of the two retentions. -/
def normalizedRow (π : X → ℝ) (μ : Y → ℝ) (L : X → X → Y → ℝ) (r : ℝ) (y t : Y) : ℝ :=
  r * μ t * ∑ a, π a * ∑ b, π b * ((L a b y - 1) * (L a b t - 1))

/-- Equal rows of the normalized Gram matrix identify identical likelihoods.
Only the two columns at the letters being compared are needed in the proof. -/
theorem normalizedRow_eq_iff (hp : ∀ a, 0 < π a) (hq : ∀ y, 0 < μ y)
    (L : X → X → Y → ℝ) {r : ℝ} (hr : 0 < r) (y z : Y) :
    normalizedRow π μ L r y = normalizedRow π μ L r z ↔ ∀ a b, L a b y = L a b z := by
  constructor
  · intro h
    let G (i j : Y) := ∑ a, π a * ∑ b, π b * ((L a b i - 1) * (L a b j - 1))
    have equal (t : Y) : G y t = G z t :=
      mul_left_cancel₀ (mul_pos hr (hq t)).ne' (congrFun h t)
    have sqsum : ∑ a, π a * ∑ b, π b * (L a b y - L a b z) ^ 2 = 0 := by
      have expand (u v : ℝ) : (u - v)^2 =
          ((u - 1) * (u - 1) - (v - 1) * (u - 1)) -
          ((u - 1) * (v - 1) - (v - 1) * (v - 1)) := by ring
      simp only [expand, mul_sub (π _), sum_sub_distrib]
      change (G y y - G z y) - (G y z - G z z) = 0
      rw [equal y, equal z, sub_self, sub_self, sub_self]
    have hn (a b : X) : 0 ≤ π b * (L a b y - L a b z)^2 :=
      mul_nonneg (hp b).le (sq_nonneg _)
    intro a b
    have ha := (sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (hp i).le (sum_nonneg fun j _ => hn i j))).mp sqsum a (mem_univ a)
    have hb := (sum_eq_zero_iff_of_nonneg (fun j _ => hn a j)).mp
      ((mul_eq_zero.mp ha).resolve_left (hp a).ne') b (mem_univ b)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hb).resolve_left (hp b).ne'))
  · intro h
    funext t
    simp only [normalizedRow, h]

end Gram

/-! ## Determinism from one slot and full support of two frames -/

abbrev Slot (E : Finset (V × V)) := Bool × ↥E

def endpoints (E : Finset (V × V)) (x : Bool → V → X) (s : Slot E) : X × X :=
  (x s.1 s.2.val.1, x s.1 s.2.val.2)

/-- A fine movie has positive conditional probability when every chosen letter
has positive likelihood at the two endpoint states of its own slot. -/
def Compatible (E : Finset (V × V)) (L : X → X → Y → ℝ) (x : Bool → V → X)
    (w : Slot E → Y) : Prop :=
  ∀ s, 0 < L (endpoints E x s).1 (endpoints E x s).2 (w s)

def PinsClass (E : Finset (V × V)) (L : X → X → Y → ℝ) (c : Y → Z) : Prop :=
  ∃ s : Slot E, s.2.val.1 ≠ s.2.val.2 ∧
    ∀ (x x' : Bool → V → X) (w w' : Slot E → Y),
      Compatible E L x w → Compatible E L x' w' →
      (∀ i, i ≠ s → w i = w' i) → c (w s) = c (w' s)

variable {E t : Finset (V × V)} [Fintype X] [Fintype Y]

private theorem choose_letter (B : Balanced π μ L) (a b : X) : ∃ y, 0 < L a b y := by
  obtain ⟨y, _, h⟩ := exists_ne_zero_of_sum_ne_zero ((B.row a b).trans_ne one_ne_zero)
  exact ⟨y, (B.nonneg a b y).lt_of_ne (right_ne_zero_of_mul h).symm⟩

/-- Hold all reports except one fixed and vary the remaining letter given its
two endpoints. A function of the other reports cannot change under this variation. -/
theorem deterministic_of_pins (B : Balanced π μ L) (pin : PinsClass E L c) :
    ∃ D : X → X → Z, ∀ a b y, 0 < L a b y → D a b = c y := by
  classical
  obtain ⟨s, hn, hs⟩ := pin
  choose pick hp using choose_letter B
  refine ⟨fun a b => c (pick a b), ?_⟩
  intro a b y hy
  let x : Bool → V → X := fun _ v => if v = s.2.val.1 then a else b
  have he : endpoints E x s = (a,b) := by simp [endpoints, x, hn.symm]
  let w : Slot E → Y := fun i => pick (endpoints E x i).1 (endpoints E x i).2
  have hw : Compatible E L x w := fun i => hp _ _
  have hw' : Compatible E L x (update w s y) := by
    intro i
    by_cases h : i = s
    · subst i
      rw [he, update_self]
      exact hy
    · rw [update_of_ne h]
      exact hw i
  have eq := hs x x w (update w s y) hw hw' (fun i h => (update_of_ne h y w).symm)
  simpa only [update_self, w, he] using eq

variable [Fintype Z] [Nonempty Z]

open Classical in
/-- The measured class masses and normalized row test, with determinism at each pair. -/
structure Coarse (μ : Y → ℝ) (L : X → X → Y → ℝ) (c : Y → Z) (D : X → X → Z) : Prop where
  equal : ∀ y z, c y = c z → ∀ a b, L a b y = L a b z
  mass : ∀ z, ∑ y, (if c y = z then μ y else 0) = (Fintype.card Z : ℝ)⁻¹
  output : ∀ a b y, 0 < L a b y → D a b = c y

omit [Fintype X] in
theorem Coarse.onto (C : Coarse μ L c D) : Surjective c := by
  intro z
  have hp : (0 : ℝ) < Fintype.card Z := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨y, _, h⟩ := exists_ne_zero_of_sum_ne_zero ((C.mass z).trans_ne (inv_pos.mpr hp).ne')
  exact ⟨y, by by_contra hn; exact h (ite_eq_right hn)⟩

omit [Nonempty Z] in
theorem Coarse.flat (C : Coarse μ L c D) (B : Balanced π μ L) (a b : X) (y : Y)
    (hy : D a b = c y) : L a b y = Fintype.card Z := by
  have h : (Fintype.card Z : ℝ)⁻¹ * L a b y = 1 := by
    rw [← C.mass (c y), sum_mul, ← B.row a b]
    refine sum_congr rfl fun z _ => ?_
    split
    · next hz => rw [C.equal z y hz a b]
    · next hz =>
        have hn : L a b z ≤ 0 := le_of_not_gt fun hp => hz ((C.output a b z hp).symm.trans hy)
        rw [hn.antisymm (B.nonneg a b z), mul_zero, zero_mul]
  exact (eq_of_inv_mul_eq_one h).symm

theorem Coarse.support (C : Coarse μ L c D) (B : Balanced π μ L) (a b : X) (y : Y) :
    0 < L a b y ↔ D a b = c y :=
  ⟨C.output a b y, fun h => (C.flat B a b y h).symm ▸ Nat.cast_pos.mpr Fintype.card_pos⟩

omit [Nonempty Z] in
theorem Coarse.scale_eq (C : Coarse μ L c D) (B : Balanced π μ L) :
    scale π μ L = Fintype.card Z :=
  scale_of_flat π μ L B.mass B.row B.nonneg _
    (fun a b y h => C.flat B a b y (C.output a b y h))

/-- Each coarse output is reachable when either endpoint is held fixed. -/
theorem Coarse.both (C : Coarse μ L c D) (B : Balanced π μ L) :
    (∀ a z, ∃ b, D a b = z) ∧ (∀ b z, ∃ a, D a b = z) := by
  constructor
  · intro a z
    obtain ⟨y, rfl⟩ := C.onto z
    obtain ⟨b, _, h⟩ := exists_ne_zero_of_sum_ne_zero ((B.src a y).trans_ne one_ne_zero)
    exact ⟨b, C.output a b y ((B.nonneg a b y).lt_of_ne (right_ne_zero_of_mul h).symm)⟩
  · intro b z
    obtain ⟨y, rfl⟩ := C.onto z
    obtain ⟨a, _, h⟩ := exists_ne_zero_of_sum_ne_zero ((B.tgt b y).trans_ne one_ne_zero)
    exact ⟨a, C.output a b y ((B.nonneg a b y).lt_of_ne (right_ne_zero_of_mul h).symm)⟩

/-! ## Counting simultaneous words by projecting to a tree -/

def word (D : X → X → Z) (E : Finset (V × V)) (x : V → X) : ↥E → Z :=
  fun i => D (x i.val.1) (x i.val.2)

/-- A pair of hidden assignments agreeing on the tree agrees on all chords. -/
def Determines (D : X → X → Z) (E t : Finset (V × V)) : Prop :=
  ∀ x x', word D t x = word D t x' → word D E x = word D E x'

variable [DecidableEq V] [Nonempty X]

omit [Fintype X] [Fintype Z] [Nonempty Z] in
private theorem realize {s : Finset V} (ht : Tree E s t) (w : V × V → Z)
    (out : ∀ a z, ∃ b, D a b = z) (back : ∀ b z, ∃ a, D a b = z) :
    ∃ x : V → X, ∀ e ∈ t, D (x e.1) (x e.2) = w e := by
  induction ht with
  | root =>
    obtain ⟨a⟩ := ‹Nonempty X›
    exact ⟨fun _ => a, by simp⟩
  | @attach s t a b e ht ha hb _ dir ih =>
    obtain ⟨x, hx⟩ := ih
    have hab : a ≠ b := by rintro rfl; exact hb ha
    have nextState : ∃ z, D (update x b z e.1) (update x b z e.2) = w e := by
      rcases dir with rfl | rfl
      · simpa only [update_of_ne hab, update_self] using out (x a) (w (a,b))
      · simpa only [update_of_ne hab, update_self] using back (x a) (w (b,a))
    obtain ⟨z, hz⟩ := nextState
    refine ⟨update x b z, ?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact hz
    have ne (v : V) (hv : v ∈ s) : v ≠ b := by rintro rfl; exact hb hv
    rw [update_of_ne (ne _ (ht.ends i hi).1), update_of_ne (ne _ (ht.ends i hi).2), hx i hi]

omit [Fintype X] [Nonempty Z] in
/-- Surjectivity onto all tree words makes equality in the counting bound
equivalent to uniqueness of the extension to the probe. -/
theorem word_count_iff {s : Finset V} (ht : Tree E s t)
    (out : ∀ a z, ∃ b, D a b = z) (back : ∀ b z, ∃ a, D a b = z) :
    Nat.card (Set.range (word D E)) = Fintype.card Z ^ t.card ↔ Determines D E t := by
  let project : Set.range (word D E) → ↥t → Z :=
    fun w i => w.val ⟨i.val, ht.subset i.property⟩
  have onto : Surjective project := by
    intro w
    obtain ⟨a⟩ := ‹Nonempty X›
    let u : V × V → Z := fun e => if h : e ∈ t then w ⟨e, h⟩ else D a a
    obtain ⟨x, hx⟩ := realize ht u out back
    refine ⟨⟨word D E x, x, rfl⟩, ?_⟩
    funext i
    change D (x i.val.1) (x i.val.2) = w i
    rw [hx i.val i.property]
    simp [u, i.property]
  have size : Nat.card (↥t → Z) = Fintype.card Z ^ t.card := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [← size]
  constructor
  · intro h x x' htree
    have bij := (Nat.bijective_iff_surjective_and_card project).mpr ⟨onto, h⟩
    exact congrArg Subtype.val
      (bij.1 (a₁ := Set.rangeFactorization (word D E) x)
        (a₂ := Set.rangeFactorization (word D E) x') htree)
  · intro h
    have inj : Injective project := by
      rintro ⟨_, x, rfl⟩ ⟨_, x', rfl⟩ he
      exact Subtype.ext (h x x' he)
    exact ((Nat.bijective_iff_surjective_and_card project).mp ⟨inj, onto⟩).2

variable [Fintype V]

omit [Nonempty X] in
/-- A deterministic coarse report fixes each chord likelihood exactly when
the chord's class is fixed by the tree. -/
theorem saturated_iff_determines (B : Balanced π μ L) (C : Coarse μ L c D) :
    Saturated E L (scale π μ L) ↔ ∀ t, Tree E univ t → Determines D E t := by
  rw [C.scale_eq B]
  constructor
  · intro sat t ht x x' htree
    choose letter hletter using choose_letter B
    let w : V × V → Y := fun e => letter (x e.1) (x e.2)
    have hw : Feasible L E w x := fun _ _ => hletter _ _
    have ht' : Feasible L t w x' := by
      intro i hi
      apply (C.support B _ _ _).mpr
      exact (congrFun htree ⟨i,hi⟩).symm.trans (C.output _ _ _ (hw i (ht.subset hi)))
    funext e
    by_cases h : e.val ∈ t
    · exact congrFun htree ⟨_,h⟩
    have hp : 0 < L (x' e.val.1) (x' e.val.2) (w e.val) := by
      rw [sat t ht w x hw x' ht' _ e.property h]
      exact Nat.cast_pos.mpr Fintype.card_pos
    exact (C.output _ _ _ (hw _ e.property)).trans (C.output _ _ _ hp).symm
  · intro det t ht w x hx x' hx' e he _
    have htree : word D t x = word D t x' := by
      funext i
      exact (C.output _ _ _ (hx _ (ht.subset i.property))).trans
        (C.output _ _ _ (hx' _ i.property)).symm
    exact C.flat B _ _ _ ((congrFun (det t ht x x' htree) ⟨e,he⟩).symm.trans
      (C.output _ _ _ (hx e he)))

/-! ## Full support in time and invariance under unknown coordinates -/

section Scramble

variable {ρ : V → ℝ}

/-- Weight of a pair of successive latent frames. -/
def latent (π : X → ℝ) (ρ : V → ℝ) (x : Bool → V → X) : ℝ := by
  classical
  exact ∏ v, π (x false v) *
    ((if x false v = x true v then ρ v else 0) + (1 - ρ v) * π (x true v))

omit [Fintype X] [Nonempty X] [DecidableEq V] in
theorem latent_pos (hp : ∀ a, 0 < π a) (hr : ∀ i, 0 < ρ i ∧ ρ i < 1)
    (x : Bool → V → X) : 0 < latent π ρ x := by
  refine prod_pos fun v _ => mul_pos (hp _) (add_pos_of_nonneg_of_pos ?_
    (mul_pos (sub_pos.mpr (hr v).2) (hp _)))
  split
  · exact (hr v).1.le
  · exact le_rfl

/-- Support of the observed class movie. The hidden assignment must have
positive mass and the chosen fine letters must all be feasible. `σ` sends
each observed position to its true slot, and `p` recodes each output. -/
def observed (E : Finset (V × V)) (π : X → ℝ) (ρ : V → ℝ)
    (L : X → X → Y → ℝ) (c : Y → Z) (σ : Perm (Slot E)) (p : Slot E → Perm Z) :
    Set (Slot E → Z) :=
  {u | ∃ x v, 0 < latent π ρ x ∧ Compatible E L x v ∧
    ∀ i, u i = p i (c (v (σ i)))}

private def scrambled (D : X → X → Z) (E : Finset (V × V))
    (σ : Perm (Slot E)) (p : Slot E → Perm Z) (w : Bool → Set.range (word D E)) :
    Slot E → Z := fun i => p i ((w (σ i).1).val (σ i).2)

omit [Fintype X] [Fintype Z] [Nonempty X] [Nonempty Z] [DecidableEq V] [Fintype V] in
private theorem scrambled_injective (σ : Perm (Slot E)) (p : Slot E → Perm Z) :
    Injective (scrambled D E σ p) := by
  intro u v h
  funext t
  apply Subtype.ext
  funext e
  have he := (p (σ.symm (t,e))).injective (congrFun h (σ.symm (t,e)))
  simpa only [Equiv.apply_symm_apply] using he

omit [Nonempty X] [Nonempty Z] [DecidableEq V] in
/-- Each pair of feasible spatial words is attainable. No time alignment
of the observed positions is assumed. -/
theorem observed_count (B : Balanced π μ L) (C : Coarse μ L c D)
    (hr : ∀ i, 0 < ρ i ∧ ρ i < 1) (σ : Perm (Slot E)) (p : Slot E → Perm Z) :
    Nat.card (observed E π ρ L c σ p) = Nat.card (Set.range (word D E)) ^ 2 := by
  have eq : observed E π ρ L c σ p = Set.range (scrambled D E σ p) := by
    ext u
    constructor
    · rintro ⟨x, v, _, hv, hu⟩
      refine ⟨fun t => Set.rangeFactorization (word D E) (x t), ?_⟩
      funext i
      rw [hu i, ← C.output _ _ _ (hv (σ i))]
      rfl
    · rintro ⟨w, rfl⟩
      choose x hx using (fun t => (w t).property)
      choose pick hp using choose_letter B
      let v : Slot E → Y := fun i => pick (endpoints E x i).1 (endpoints E x i).2
      have hv : Compatible E L x v := fun i => hp _ _
      refine ⟨x, v, latent_pos B.prior hr x, hv, ?_⟩
      intro i
      rw [← C.output _ _ _ (hv (σ i)), scrambled, ← hx]
      rfl
  rw [eq, Nat.card_range_of_injective (scrambled_injective σ p), Nat.card_fun,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]

/-- The clock-free counting test is exact after the coarse checks. -/
theorem count_iff_saturated [Nonempty V] (B : Balanced π μ L) (C : Coarse μ L c D)
    (conn : Connected fun i j => (i,j) ∈ E)
    (hr : ∀ i, 0 < ρ i ∧ ρ i < 1) (σ : Perm (Slot E)) (p : Slot E → Perm Z) :
    Nat.card (observed E π ρ L c σ p) = Fintype.card Z ^ (2 * (Fintype.card V - 1)) ↔
      Saturated E L (scale π μ L) := by
  have tree (t : Finset (V × V)) (ht : Tree E univ t) :
      Nat.card (Set.range (word D E)) = Fintype.card Z ^ (Fintype.card V - 1) ↔
        Determines D E t := by
    have hc : t.card = Fintype.card V - 1 := by rw [← card_univ, ← ht.card, Nat.add_sub_cancel]
    rw [← hc]
    exact word_count_iff ht (C.both B).1 (C.both B).2
  rw [observed_count B C hr, Nat.mul_comm, pow_mul,
    (Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0)).eq_iff,
    saturated_iff_determines B C]
  constructor
  · exact fun h t ht => (tree t ht).mp h
  · intro det
    obtain ⟨i⟩ := ‹Nonempty V›
    obtain ⟨t, ht⟩ := spanning_tree E conn i
    exact (tree t ht).mpr (det t ht)

end Scramble

/-! ## The other checks are necessary for a difference model -/

omit [DecidableEq V] [Fintype V] [Nonempty Z] in
private theorem coarse_of_difference (B : Balanced π μ L) (onto : Surjective c)
    (rows : ∀ y z, c y = c z ↔ ∀ a b, L a b y = L a b z)
    (hm : DifferenceModel π (fun a b y => μ y * L a b y)) : ∃ D, Coarse μ L c D := by
  classical
  obtain ⟨H, _, _, f, ν, _, _, _, disj, factor, flat⟩ :=
    DifferenceModel.scale π μ L B.letter B.src hm
  have move (a b u v : X) (y z : Y) (hy : 0 < L a b y) (hz : 0 < L a b z)
      (hp : 0 < L u v y) : 0 < L u v z := by
    have same : f v * (f u)⁻¹ = f b * (f a)⁻¹ := by
      apply disj _ _ y
      · rw [← factor]
        exact mul_pos (B.letter y) hp
      rw [← factor]
      exact mul_pos (B.letter y) hy
    have ht := mul_pos (B.letter z) hz
    rw [factor, ← same, ← factor] at ht
    exact pos_of_mul_pos_right ht (B.letter z).le
  have shared (a b : X) (y z : Y) (hy : 0 < L a b y) (hz : 0 < L a b z) : c y = c z := by
    apply (rows y z).mpr
    intro u v
    rcases (B.nonneg u v y).eq_or_lt with h | h
    · have h' : L u v z ≤ 0 := le_of_not_gt fun hp => (move a b u v z y hz hy hp).ne h
      exact h.symm.trans (h'.antisymm (B.nonneg u v z)).symm
    rw [flat u v y h, flat u v z (move a b u v y z hy hz h)]
  choose pick hp using choose_letter B
  refine ⟨fun a b => c (pick a b), fun y z => (rows y z).mp, ?_,
    fun a b y hy => shared _ _ _ _ (hp a b) hy⟩
  have mass (q : Z) : (∑ y, if c y = q then μ y else 0) = (Fintype.card H : ℝ)⁻¹ := by
    obtain ⟨y, rfl⟩ := onto q
    obtain ⟨a⟩ := ‹Nonempty X›
    obtain ⟨b, _, h⟩ := exists_ne_zero_of_sum_ne_zero ((B.src a y).trans_ne one_ne_zero)
    have hy := (B.nonneg a b y).lt_of_ne (right_ne_zero_of_mul h).symm
    apply eq_inv_of_mul_eq_one_left
    rw [sum_mul, ← B.row a b]
    refine sum_congr rfl fun z _ => ?_
    split
    · next hz => rw [(rows z y).mp hz a b, flat a b y hy]
    · next hz =>
        have hn : L a b z ≤ 0 := le_of_not_gt fun hpos => hz (shared a b z y hpos hy)
        rw [hn.antisymm (B.nonneg a b z), mul_zero, zero_mul]
  have total : (Fintype.card Z : ℝ) * (Fintype.card H : ℝ)⁻¹ = 1 := by
    calc
      _ = ∑ _ : Z, (Fintype.card H : ℝ)⁻¹ := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ = ∑ q, ∑ y, if c y = q then μ y else 0 := sum_congr rfl fun q _ => (mass q).symm
      _ = 1 := by rw [sum_comm]; simpa using B.norm
  intro q
  exact (mass q).trans (eq_inv_of_mul_eq_one_right total)

omit [Fintype V] in
private theorem tree_colour {s : Finset V} (ht : Tree E s t) :
    ∃ k : V → Fin 3, ∀ i j, (i,j) ∈ t → k i ≠ k j := by
  induction ht with
  | root => exact ⟨fun _ => 0, by simp⟩
  | @attach s t a b e ht ha hb _ dir ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨z, hz⟩ := exists_ne (k a)
    have ne (v : V) (hv : v ∈ s) : v ≠ b := by rintro rfl; exact hb hv
    refine ⟨update k b z, ?_⟩
    intro i j h
    rcases mem_insert.mp h with he | he
    · rcases dir with rfl | rfl <;> cases he
      · rw [update_of_ne (ne a ha), update_self]
        exact hz.symm
      · rw [update_of_ne (ne a ha), update_self]
        exact hz
    rw [update_of_ne (ne i (ht.ends _ he).1), update_of_ne (ne j (ht.ends _ he).2)]
    exact hk i j he


omit [Nonempty X] in
private theorem pins_of_saturated [Nonempty V] (B : Balanced π μ L) (C : Coarse μ L c D)
    (asym : ∀ i j, (i,j) ∈ E → (j,i) ∉ E)
    (conn : Connected fun i j => (i,j) ∈ E)
    (hχ : ¬ ∃ k : V → Fin 3, ∀ i j, (i,j) ∈ E → k i ≠ k j)
    (sat : Saturated E L (scale π μ L)) : PinsClass E L c := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨t, ht⟩ := spanning_tree E conn v
  obtain ⟨e, he, hn⟩ : ∃ e ∈ E, e ∉ t := by
    by_contra! h
    obtain ⟨k, hk⟩ := tree_colour ht
    exact hχ ⟨k, fun i j hij => hk i j (h _ hij)⟩
  have ne : e.1 ≠ e.2 := by
    rcases e with ⟨i,j⟩
    change i ≠ j
    rintro rfl
    exact asym i i he he
  let s : Slot E := (false, ⟨e,he⟩)
  refine ⟨s, ne, ?_⟩
  intro x x' w w' hw hw' same
  have eq (i : Slot E) (hi : i ≠ s) :
      D (endpoints E x i).1 (endpoints E x i).2 =
      D (endpoints E x' i).1 (endpoints E x' i).2 := by
    rw [C.output _ _ _ (hw i), same i hi, C.output _ _ _ (hw' i)]
  have tree : word D t (x false) = word D t (x' false) := by
    funext i
    apply eq (false, ⟨i.val, ht.subset i.property⟩)
    intro h
    have hi : i.val = e := congrArg (fun j : Slot E => j.2.val) h
    exact hn (hi ▸ i.property)
  rw [← C.output _ _ _ (hw s), ← C.output _ _ _ (hw' s)]
  exact congrFun ((saturated_iff_determines B C).mp sat t ht _ _ tree) ⟨e,he⟩

omit [Nonempty X] [Nonempty Z] in
theorem Coarse.at_least_two (C : Coarse μ L c D) (B : Balanced π μ L)
    (hne : ∃ a b a' b' y, L a b y ≠ L a' b' y) : 2 ≤ Fintype.card Z := by
  obtain ⟨a, b, a', b', y, h⟩ := hne
  by_contra! hsmall
  have one : Subsingleton Z := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  exact h ((C.flat B a b y (Subsingleton.elim _ _)).trans
    (C.flat B a' b' y (Subsingleton.elim _ _)).symm)

/-- An observable version of the single-slot check. The input is just a set
of fine movies together with a separately named class map at each position. -/
def ObservedPin (S : Set (Slot E → Y)) (decode : Slot E → Y → Z) : Prop :=
  ∃ i, ∀ u ∈ S, ∀ v ∈ S, (∀ j, j ≠ i → u j = v j) → decode i (u i) = decode i (v i)

omit [DecidableEq V] [Fintype Z] [Nonempty Z] [Nonempty X] in
/-- Pinning is invariant under all permitted scrambles. Full support of the
refresh process makes both implications valid on the exact fine movie support. -/
theorem observedPin_iff (B : Balanced π μ L) (loop : ∀ i, (i,i) ∉ E)
    {ρ : V → ℝ} (hr : ∀ i, 0 < ρ i ∧ ρ i < 1)
    (σ : Perm (Slot E)) (q : Slot E → Perm Y) (p : Slot E → Perm Z) :
    ObservedPin (observed E π ρ L id σ q) (fun i y => p i (c ((q i).symm y))) ↔
      PinsClass E L c := by
  constructor
  · rintro ⟨i, hi⟩
    have ne (e : ↥E) : e.val.1 ≠ e.val.2 := by
      rcases e with ⟨⟨a,b⟩,hab⟩
      change a ≠ b
      rintro rfl
      exact loop a hab
    refine ⟨σ i, ne (σ i).2, ?_⟩
    intro x x' w w' hw hw' same
    have eq := hi (fun j => q j (w (σ j))) ⟨x, w, latent_pos B.prior hr x, hw, fun _ => rfl⟩
      (fun j => q j (w' (σ j))) ⟨x', w', latent_pos B.prior hr x', hw', fun _ => rfl⟩
      (fun j hj => congrArg (q j) (same _ (σ.injective.ne hj)))
    simpa using eq
  · rintro ⟨s, _, hs⟩
    refine ⟨σ.symm s, ?_⟩
    rintro u ⟨x,w,_,hw,hu⟩ v ⟨x',w',_,hw',hv⟩ same
    have eq (j : Slot E) (hj : j ≠ s) : w j = w' j := by
      have h := same (σ.symm j) (σ.symm.injective.ne hj)
      rw [hu, hv] at h
      simpa using h
    rw [hu, hv]
    simp only [id, symm_apply_apply, apply_symm_apply, hs x x' w w' hw hw' eq]

omit [Nonempty X] in
/-- The two columns used in the Gram argument can themselves have unrelated
letter names. The resulting equivalence relation is independent of the rate. -/
theorem relabel_rows (B : Balanced π μ L) {r : ℝ} (hr : 0 < r)
    (p q : Perm Y) (y z : Y) :
    (fun t => normalizedRow π μ L r (p.symm y) (q.symm t)) =
      (fun t => normalizedRow π μ L r (p.symm z) (q.symm t)) ↔
      ∀ a b, L a b (p.symm y) = L a b (p.symm z) := by
  rw [← normalizedRow_eq_iff B.prior B.letter L hr]
  constructor
  · intro h
    funext t
    simpa only [symm_apply_apply] using congrFun h (q t)
  · intro h
    rw [h]

open Classical in
/-- Page 9 after forming tracks and recovering the vertex count. Use exactly
the classes of equal normalized rows, one representative name per class.
The two tests on classes and the count together characterize equation (1).
The count is unchanged by a permutation mixing different times and edges. -/
theorem two_frame_test [Nonempty V] (B : Balanced π μ L)
    (hne : ∃ a b a' b' y, L a b y ≠ L a' b' y)
    (asym : ∀ i j, (i,j) ∈ E → (j,i) ∉ E)
    (conn : Connected fun i j => (i,j) ∈ E)
    (hχ : ¬ ∃ k : V → Fin 3, ∀ i j, (i,j) ∈ E → k i ≠ k j)
    {ρ : V → ℝ} (hr : ∀ i, 0 < ρ i ∧ ρ i < 1)
    {r : ℝ} (hprod : 0 < r) (onto : Surjective c)
    (rows : ∀ y z, c y = c z ↔ normalizedRow π μ L r y = normalizedRow π μ L r z)
    (σ : Perm (Slot E)) (q : Slot E → Perm Y) (p : Slot E → Perm Z) :
    (ObservedPin (observed E π ρ L id σ q) (fun i y => p i (c ((q i).symm y))) ∧
      2 ≤ Fintype.card Z ∧
      (∀ z, ∑ y, (if c y = z then μ y else 0) = (Fintype.card Z : ℝ)⁻¹) ∧
      Nat.card (observed E π ρ L c σ p) = Fintype.card Z ^ (2 * (Fintype.card V - 1))) ↔
      DifferenceModel π (fun a b y => μ y * L a b y) := by
  rw [observedPin_iff B (fun i h => asym i i h h) hr]
  have roweq (y z : Y) : c y = c z ↔ ∀ a b, L a b y = L a b z :=
    (rows y z).trans (normalizedRow_eq_iff B.prior B.letter L hprod y z)
  constructor
  · rintro ⟨pin, _, mass, count⟩
    obtain ⟨D, out⟩ := deterministic_of_pins B pin
    have C : Coarse μ L c D := ⟨fun y z => (roweq y z).mp, mass, out⟩
    exact difference_of_saturated B asym conn hχ ((count_iff_saturated B C conn hr σ p).mp count)
  · intro hm
    obtain ⟨D, C⟩ := coarse_of_difference B onto roweq hm
    have sat : Saturated E L (scale π μ L) := saturated_of_difference B hm
    exact ⟨pins_of_saturated B C asym conn hχ sat, C.at_least_two B hne, C.mass,
      (count_iff_saturated B C conn hr σ p).mpr sat⟩

end MemoryProbe.Frames
