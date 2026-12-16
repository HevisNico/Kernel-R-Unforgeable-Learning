import NegPoly

/-! # A superpolynomial lower bound at `Fisch(n) - 2` NOT gates (Kardeş, Theorem 6.1, with POLY)

Circuits are the straight-line programs of `NegPoly.lean` (`NSeq`, `HasNegCircuit`: every gate,
inputs and constants included, is counted). `Fisch(n) = ⌈log₂ (n + 1)⌉` is Fischer's negation
count: with `Fisch(n)` NOT gates every function has a circuit of polynomial overhead (Fischer
1975, not formalized here). Kardeş (arXiv 2612.00464, 2026, Theorem 6.1) gives an NP function
needing size `2^Ω̃(n^(1/4))` at `Fisch(n) - 2` NOT gates, from an (unformalized) monotone clique
bound. Here the seed is Andreev's polynomial function with its machine-checked monotone bound
(`poly_exp_sharp`).

Main results (all `sorry`-free):
* `NSeqZ`, `notVal`, `NSeqZ.lex`, `NSeqZ.lex_lt` (**lexicographic NOT vector**): read the NOT
  outputs `z₁ … z_r` (topological order) as the binary number `notVal` with `z₁` most
  significant. For `x ≤ y`: `notVal y ≤ notVal x`, every gate is monotone on pairs with equal
  NOT vector, and the vector strictly drops whenever an entry drops (`f x = 1`, `f y = 0`).
  `NSeqZ.zeroWorld`: replacing NOT gates by `0` gives a monotone program of the same length
  that is correct wherever all NOT outputs are `0`.
* `markov_construct`, `markov_potential_iff` (**Markov's theorem, potential form**): `φ` has a
  circuit with `≤ r` NOT gates iff there is a monotone `D : inputs → [0, 2^r)` on whose level
  sets `φ` is monotone. (`⇐`: bits of `D` from the top, each from the inputs and the negated
  bits above it by monotone gates, `Mono.inMono`, `NSeq.extend`.)
* `kardesFn a h` = `[|x| even]` on `|x| ≤ a`, `h` above (**Kardeş, Lemma 6.2**, `a = 2^(r+1) - 3`):
  - (2) `NSeqZ.kardes_not_zero`: in a circuit with `≤ r` NOT gates every NOT output is `0` on
    `|x| ≥ a` (counting argument `NSeqZ.parity_potential`);
  - (3) `kardes_restrict`, `kardesFn_restrict`: for every subcube (substitution) inside
    `|x| > a`, a circuit with `s` gates and `≤ r` NOTs yields a monotone circuit with `s` gates
    for the restriction of `h`;
  - (1) `kardesFn_inversion`: for monotone `h`, `r ≥ 1`, `a ≤ n`, the least number of NOT gates
    is exactly `r` (`kardesFn_not_count`, `kardesFn_circuit`).
* `fischFn p t m` on `n = 2^m - 1` inputs (`FischIn p m = Ent p ⊕ padding`): parity below
  weight `2^(m-1) - 3`, `polyFn p t` of the `p²` matrix coordinates above.
  - `fisch_poly_lower`, `fisch_poly_sharp`: if `p² ≤ 2^(m-1) + 1`, every circuit with at most
    `m - 2 = Fisch(n) - 2` NOT gates has `≥ 8^t / 2` gates (with the primes of
    `poly_exp_sharp`); `fisch_circuit`, `fisch_not_count`: `m - 2` NOTs suffice and are needed.
  - `fisch_poly_exponential` (packaged): for every `t ≥ 2` there are `p`, `m` with
    `n = 2^m - 1 ≤ 2^16 t⁴ (log₂ t + 1)²`, `⌈log₂ (n+1)⌉ = m`, `I(F) = m - 2`, and every
    circuit for `F` with `≤ Fisch(n) - 2` NOT gates has `≥ 8^t / 2 = 2^Ω(n^(1/4) / √(log n))`
    gates.

`F` is in NP (witness: the `t` coefficients of the polynomial). One more NOT gate is the
frontier: by Kardeş's Theorem 6.3, if `NP ⊆ P/poly` then every NP family `f` with
`I(f) ≤ Fisch(n) - 1` has polynomial-size circuits with `Fisch(n) - 1` NOT gates; so a
superpolynomial bound at `Fisch(n) - 1` for an NP function (such as this `F`) would prove
`NP ⊄ P/poly`. -/

namespace MonoCircuit

open Finset

set_option linter.unusedSectionVars false

/-! ## The lexicographic NOT vector -/

section NotVector

variable {X : Type} [DecidableEq X]

/-- `NSeqZ l zs`: `l` (newest entry first) is a straight-line program over
`{var, const, AND, OR, NOT}` (as in `NSeq`) and `zs` lists the outputs of its NOT gates, newest
first. -/
inductive NSeqZ : List ((X → Bool) → Bool) → List ((X → Bool) → Bool) → Prop
  | nil : NSeqZ [] []
  | var {l zs} (i : X) : NSeqZ l zs → NSeqZ ((fun x => x i) :: l) zs
  | const {l zs} (b : Bool) : NSeqZ l zs → NSeqZ ((fun _ => b) :: l) zs
  | and {l zs} {f g} : NSeqZ l zs → f ∈ l → g ∈ l → NSeqZ ((fun x => f x && g x) :: l) zs
  | or {l zs} {f g} : NSeqZ l zs → f ∈ l → g ∈ l → NSeqZ ((fun x => f x || g x) :: l) zs
  | neg {l zs} {f} : NSeqZ l zs → f ∈ l →
      NSeqZ ((fun x => !f x) :: l) ((fun x => !f x) :: zs)

/-- Every program with `k` NOT gates has a list of `k` NOT outputs. -/
theorem NSeq.nseqZ {l : List ((X → Bool) → Bool)} {k : ℕ} (h : NSeq l k) :
    ∃ zs, NSeqZ l zs ∧ zs.length = k := by
  induction h with
  | nil => exact ⟨[], .nil, rfl⟩
  | var i _ ih => obtain ⟨zs, h, hl⟩ := ih; exact ⟨zs, h.var i, hl⟩
  | const b _ ih => obtain ⟨zs, h, hl⟩ := ih; exact ⟨zs, h.const b, hl⟩
  | and _ hf hg ih => obtain ⟨zs, h, hl⟩ := ih; exact ⟨zs, h.and hf hg, hl⟩
  | or _ hf hg ih => obtain ⟨zs, h, hl⟩ := ih; exact ⟨zs, h.or hf hg, hl⟩
  | neg _ hf ih => obtain ⟨zs, h, hl⟩ := ih; exact ⟨_, h.neg hf, by simp [hl]⟩

theorem NSeqZ.nseq {l zs : List ((X → Bool) → Bool)} (h : NSeqZ l zs) : NSeq l zs.length := by
  induction h with
  | nil => exact .nil
  | var i _ ih => exact ih.var i
  | const b _ ih => exact ih.const b
  | and _ hf hg ih => exact ih.and hf hg
  | or _ hf hg ih => exact ih.or hf hg
  | neg _ hf ih => exact ih.neg hf

/-- The NOT vector `(z₁(x), …, z_r(x))` (topological order) read as a binary number with `z₁`
as the most significant bit. `zs` is newest first, so its head is the least significant bit;
the numerical order is the lexicographic order of NOT vectors. -/
def notVal : List ((X → Bool) → Bool) → (X → Bool) → ℕ
  | [], _ => 0
  | z :: zs, x => 2 * notVal zs x + (z x).toNat

theorem notVal_lt (zs : List ((X → Bool) → Bool)) (x : X → Bool) :
    notVal zs x < 2 ^ zs.length := by
  induction zs with
  | nil => simp [notVal]
  | cons z zs ih =>
    have := Bool.toNat_le (z x)
    simp only [notVal, List.length_cons, pow_succ]
    omega

theorem notVal_eq_zero (zs : List ((X → Bool) → Bool)) (x : X → Bool) :
    notVal zs x = 0 ↔ ∀ z ∈ zs, z x = false := by
  induction zs with
  | nil => simp [notVal]
  | cons z zs ih =>
    simp only [notVal, List.mem_cons, forall_eq_or_imp]
    cases z x <;> simp [ih]

/-- **Lexicographic monotonicity of the NOT vector.** For inputs `x ≤ y` the NOT vector does
not increase (`notVal zs y ≤ notVal zs x`), and every entry of the program is monotone on pairs
`x ≤ y` with the same NOT vector. -/
theorem NSeqZ.lex {l zs : List ((X → Bool) → Bool)} (h : NSeqZ l zs) :
    (∀ x y, Le x y → notVal zs y ≤ notVal zs x) ∧
      ∀ f ∈ l, ∀ x y, Le x y → notVal zs x = notVal zs y → f x = true → f y = true := by
  induction h with
  | nil => exact ⟨fun _ _ _ => le_rfl, fun f hf => by cases hf⟩
  | @var l zs i _ ih =>
    refine ⟨ih.1, fun f hf x y hxy hv => ?_⟩
    rcases List.mem_cons.1 hf with rfl | hf
    · exact hxy i
    · exact ih.2 f hf x y hxy hv
  | @const l zs b _ ih =>
    refine ⟨ih.1, fun f hf x y hxy hv => ?_⟩
    rcases List.mem_cons.1 hf with rfl | hf
    · exact id
    · exact ih.2 f hf x y hxy hv
  | @and l zs f g _ hf hg ih =>
    refine ⟨ih.1, fun f' hf' x y hxy hv => ?_⟩
    rcases List.mem_cons.1 hf' with rfl | hf'
    · simp only [Bool.and_eq_true]
      exact fun h => ⟨ih.2 f hf x y hxy hv h.1, ih.2 g hg x y hxy hv h.2⟩
    · exact ih.2 f' hf' x y hxy hv
  | @or l zs f g _ hf hg ih =>
    refine ⟨ih.1, fun f' hf' x y hxy hv => ?_⟩
    rcases List.mem_cons.1 hf' with rfl | hf'
    · simp only [Bool.or_eq_true]
      rintro (h | h)
      · exact Or.inl (ih.2 f hf x y hxy hv h)
      · exact Or.inr (ih.2 g hg x y hxy hv h)
    · exact ih.2 f' hf' x y hxy hv
  | @neg l zs f _ hf ih =>
    refine ⟨fun x y hxy => ?_, fun f' hf' x y hxy hv => ?_⟩
    · have h1 := ih.1 x y hxy
      have h2 := ih.2 f hf x y hxy
      simp only [notVal]
      rcases Nat.lt_or_ge (notVal zs y) (notVal zs x) with hlt | hge
      · have := Bool.toNat_le (!f y)
        omega
      · have heq : notVal zs x = notVal zs y := le_antisymm hge h1
        have h3 := h2 heq
        cases hfx : f x <;> cases hfy : f y <;> simp_all
    · simp only [notVal] at hv
      have hx := Bool.toNat_le (!f x)
      have hy := Bool.toNat_le (!f y)
      have hv' : notVal zs x = notVal zs y := by omega
      rcases List.mem_cons.1 hf' with rfl | hf'
      · have : (!f x).toNat = (!f y).toNat := by omega
        intro h1
        cases hfx : f x <;> cases hfy : f y <;> simp_all
      · exact ih.2 f' hf' x y hxy hv'

/-- **Strict decrease.** If an entry `f` of the program drops (`x ≤ y`, `f x = 1`, `f y = 0`),
the NOT vector strictly decreases. -/
theorem NSeqZ.lex_lt {l zs : List ((X → Bool) → Bool)} (h : NSeqZ l zs) {f : (X → Bool) → Bool}
    (hf : f ∈ l) {x y : X → Bool} (hxy : Le x y) (hx : f x = true) (hy : f y = false) :
    notVal zs y < notVal zs x := by
  rcases Nat.lt_or_ge (notVal zs y) (notVal zs x) with hlt | hge
  · exact hlt
  · have heq : notVal zs x = notVal zs y := le_antisymm hge (h.lex.1 x y hxy)
    have := h.lex.2 f hf x y hxy heq hx
    rw [hy] at this; exact absurd this Bool.false_ne_true

/-- **Zeroing the NOT gates.** Replacing every NOT gate by the constant `0` gives a monotone
program of the same length whose entries agree with those of the original program on every
input where all NOT outputs are `0`. -/
theorem NSeqZ.zeroWorld {l zs : List ((X → Bool) → Bool)} (h : NSeqZ l zs) :
    ∃ l', MonoSeq l' ∧ l'.length = l.length ∧
      ∀ f ∈ l, ∃ f' ∈ l', ∀ x, (∀ z ∈ zs, z x = false) → f x = f' x := by
  induction h with
  | nil => exact ⟨[], .nil, rfl, fun f hf => by cases hf⟩
  | @var l zs i _ ih =>
    obtain ⟨l', hl', hlen, hmem⟩ := ih
    refine ⟨(fun x => x i) :: l', hl'.var i, by simp [hlen], fun f hf => ?_⟩
    rcases List.mem_cons.1 hf with rfl | hf
    · exact ⟨_, List.mem_cons_self, fun _ _ => rfl⟩
    · obtain ⟨f', hf', hagree⟩ := hmem f hf
      exact ⟨f', List.mem_cons_of_mem _ hf', hagree⟩
  | @const l zs b _ ih =>
    obtain ⟨l', hl', hlen, hmem⟩ := ih
    refine ⟨(fun _ => b) :: l', hl'.const b, by simp [hlen], fun f hf => ?_⟩
    rcases List.mem_cons.1 hf with rfl | hf
    · exact ⟨_, List.mem_cons_self, fun _ _ => rfl⟩
    · obtain ⟨f', hf', hagree⟩ := hmem f hf
      exact ⟨f', List.mem_cons_of_mem _ hf', hagree⟩
  | @and l zs f g _ hf hg ih =>
    obtain ⟨l', hl', hlen, hmem⟩ := ih
    obtain ⟨f', hf', hfa⟩ := hmem f hf
    obtain ⟨g', hg', hga⟩ := hmem g hg
    refine ⟨(fun x => f' x && g' x) :: l', hl'.and hf' hg', by simp [hlen], fun f₀ hf₀ => ?_⟩
    rcases List.mem_cons.1 hf₀ with rfl | hf₀
    · exact ⟨_, List.mem_cons_self, fun x hx => by simp only [hfa x hx, hga x hx]⟩
    · obtain ⟨f₀', hf₀', hagree⟩ := hmem f₀ hf₀
      exact ⟨f₀', List.mem_cons_of_mem _ hf₀', hagree⟩
  | @or l zs f g _ hf hg ih =>
    obtain ⟨l', hl', hlen, hmem⟩ := ih
    obtain ⟨f', hf', hfa⟩ := hmem f hf
    obtain ⟨g', hg', hga⟩ := hmem g hg
    refine ⟨(fun x => f' x || g' x) :: l', hl'.or hf' hg', by simp [hlen], fun f₀ hf₀ => ?_⟩
    rcases List.mem_cons.1 hf₀ with rfl | hf₀
    · exact ⟨_, List.mem_cons_self, fun x hx => by simp only [hfa x hx, hga x hx]⟩
    · obtain ⟨f₀', hf₀', hagree⟩ := hmem f₀ hf₀
      exact ⟨f₀', List.mem_cons_of_mem _ hf₀', hagree⟩
  | @neg l zs f _ hf ih =>
    obtain ⟨l', hl', hlen, hmem⟩ := ih
    refine ⟨(fun _ => false) :: l', hl'.const false, by simp [hlen], fun f₀ hf₀ => ?_⟩
    rcases List.mem_cons.1 hf₀ with rfl | hf₀
    · exact ⟨_, List.mem_cons_self, fun x hx => hx _ List.mem_cons_self⟩
    · obtain ⟨f₀', hf₀', hagree⟩ := hmem f₀ hf₀
      exact ⟨f₀', List.mem_cons_of_mem _ hf₀', fun x hx =>
        hagree x fun z hz => hx z (List.mem_cons_of_mem _ hz)⟩

end NotVector

/-! ## Markov's theorem, potential form -/

section Markov

variable {X : Type} [DecidableEq X]

theorem MonoSeq.append {l₁ l₂ : List ((X → Bool) → Bool)} (h₁ : MonoSeq l₁) (h₂ : MonoSeq l₂) :
    MonoSeq (l₂ ++ l₁) := by
  induction h₂ with
  | nil => simpa using h₁
  | var i _ ih => exact ih.var i
  | const b _ ih => exact ih.const b
  | and _ hf hg ih => exact ih.and (List.mem_append_left _ hf) (List.mem_append_left _ hg)
  | or _ hf hg ih => exact ih.or (List.mem_append_left _ hf) (List.mem_append_left _ hg)

/-- `f` is an entry of some monotone program. -/
def InMono (f : (X → Bool) → Bool) : Prop := ∃ l, MonoSeq l ∧ f ∈ l

theorem InMono.and {f g : (X → Bool) → Bool} (hf : InMono f) (hg : InMono g) :
    InMono fun x => f x && g x := by
  obtain ⟨l₁, h₁, hf₁⟩ := hf
  obtain ⟨l₂, h₂, hg₂⟩ := hg
  exact ⟨_, (h₁.append h₂).and (List.mem_append_right _ hf₁) (List.mem_append_left _ hg₂),
    List.mem_cons_self⟩

theorem InMono.or {f g : (X → Bool) → Bool} (hf : InMono f) (hg : InMono g) :
    InMono fun x => f x || g x := by
  obtain ⟨l₁, h₁, hf₁⟩ := hf
  obtain ⟨l₂, h₂, hg₂⟩ := hg
  exact ⟨_, (h₁.append h₂).or (List.mem_append_right _ hf₁) (List.mem_append_left _ hg₂),
    List.mem_cons_self⟩

theorem inMono_monomial (T : Finset X) : InMono fun x => decide (∀ z ∈ T, x z = true) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨[fun _ => true], MonoSeq.nil.const true, by simp⟩
  | insert z T hz ih =>
    have : (fun x : X → Bool => decide (∀ w ∈ insert z T, x w = true)) =
        fun x => (fun x : X → Bool => x z) x && (fun x => decide (∀ w ∈ T, x w = true)) x := by
      funext x; simp
    rw [this]
    exact InMono.and ⟨_, MonoSeq.nil.var z, List.mem_cons_self⟩ ih

theorem inMono_dnf (F : Finset (Finset X)) :
    InMono fun x => decide (∃ T ∈ F, ∀ z ∈ T, x z = true) := by
  induction F using Finset.induction_on with
  | empty => exact ⟨[fun _ => false], MonoSeq.nil.const false, by simp⟩
  | insert T F hT ih =>
    have : (fun x : X → Bool => decide (∃ T' ∈ insert T F, ∀ z ∈ T', x z = true)) =
        fun x => (fun x => decide (∀ z ∈ T, x z = true)) x ||
          (fun x => decide (∃ T' ∈ F, ∀ z ∈ T', x z = true)) x := by
      funext x; simp
    rw [this]
    exact (inMono_monomial T).or ih

/-- Every monotone function on a finite set of variables has a monotone program (its DNF). -/
theorem Mono.inMono [Fintype X] {G : (X → Bool) → Bool} (hG : Mono G) : InMono G := by
  have : G = fun x => decide (∃ T ∈ (univ.filter fun w => G w = true).image
      (fun w => univ.filter fun z => w z = true), ∀ z ∈ T, x z = true) := by
    funext x
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · intro hx; exact ⟨_, ⟨x, hx, rfl⟩, fun z hz => by simpa using hz⟩
    · rintro ⟨T, ⟨w, hw, rfl⟩, hT⟩
      exact hG w x (fun z hz => hT z (by simpa using hz)) hw
  rw [this]; convert inMono_dnf (X := X) _

/-- The input variables (and the constant `1`) as a monotone program. -/
theorem vars_prog [Fintype X] : ∃ l : List ((X → Bool) → Bool), MonoSeq l ∧
    (fun _ => true) ∈ l ∧ ∀ i, (fun x => x i) ∈ l := by
  have H : ∀ L : List X, ∃ l : List ((X → Bool) → Bool), MonoSeq l ∧
      (fun _ => true) ∈ l ∧ ∀ i ∈ L, (fun x => x i) ∈ l := by
    intro L
    induction L with
    | nil => exact ⟨_, MonoSeq.nil.const true, List.mem_cons_self, fun _ h => by cases h⟩
    | cons a L ih =>
      obtain ⟨l, hl, ht, hv⟩ := ih
      refine ⟨_, hl.var a, List.mem_cons_of_mem _ ht, fun i hi => ?_⟩
      rcases List.mem_cons.1 hi with rfl | hi
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hv i hi)
  obtain ⟨l, hl, ht, hv⟩ := H (univ : Finset X).toList
  exact ⟨l, hl, ht, fun i => hv i (mem_toList.2 (mem_univ i))⟩

/-- **Monotone extension.** If `φ` is monotone with respect to the functions `σ z` already
computed by a program `l` (`σ x ≤ σ y` pointwise implies `φ x ≤ φ y`), then `φ` can be
added to `l` with monotone gates only (no new NOT gate). -/
theorem NSeq.extend {Z : Type} [DecidableEq Z] [Fintype Z] {l : List ((X → Bool) → Bool)}
    {k : ℕ} (hl : NSeq l k) (σ : Z → (X → Bool) → Bool) (hσ : ∀ z, σ z ∈ l)
    (φ : (X → Bool) → Bool)
    (hφ : ∀ x y, (∀ z, σ z x = true → σ z y = true) → φ x = true → φ y = true) :
    ∃ l', NSeq l' k ∧ (∀ f ∈ l, f ∈ l') ∧ φ ∈ l' := by
  classical
  let G : (Z → Bool) → Bool := fun w =>
    decide (∃ x, (∀ z, σ z x = true → w z = true) ∧ φ x = true)
  have hG : Mono G := by
    intro w w' hww' hw
    simp only [G, decide_eq_true_eq] at hw ⊢
    obtain ⟨x, hx, hφx⟩ := hw
    exact ⟨x, fun z hz => hww' z (hx z hz), hφx⟩
  obtain ⟨m, hm, hGm⟩ := hG.inMono
  obtain ⟨l', hl', -, hsub, hmem⟩ := hl.compose σ hσ hm
  refine ⟨l', hl', hsub, ?_⟩
  have : (fun x => G fun z => σ z x) = φ := by
    funext x
    apply Bool.eq_iff_iff.2
    simp only [G, decide_eq_true_eq]
    constructor
    · rintro ⟨x', hx', hφx'⟩; exact hφ x' x hx' hφx'
    · intro hx; exact ⟨x, fun z hz => hz, hx⟩
  rw [← this]; exact hmem G hGm

/-- If `u ≤ v < 2^r` and every bit `q ∈ [j, r)` of `v` is at most the corresponding bit of
`u`, then `u` and `v` agree above bit `j`. -/
theorem div_eq_of_bits {u v r j : ℕ} (huv : u ≤ v) (hv : v < 2 ^ r)
    (hbits : ∀ q, j ≤ q → q < r → v / 2 ^ q % 2 = 1 → u / 2 ^ q % 2 = 1) :
    u / 2 ^ j = v / 2 ^ j := by
  have key : ∀ c e, e + c = r → j ≤ e → u / 2 ^ e = v / 2 ^ e := by
    intro c
    induction c with
    | zero =>
      intro e he _
      rw [Nat.add_zero] at he
      subst he
      rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt hv]
    | succ c ih =>
      intro e he hje
      have h1 := ih (e + 1) (by omega) (by omega)
      have h2 : ∀ w : ℕ, w / 2 ^ (e + 1) = w / 2 ^ e / 2 := fun w => by
        rw [pow_succ, Nat.div_div_eq_div_mul]
      rw [h2, h2] at h1
      have h3 : u / 2 ^ e ≤ v / 2 ^ e := Nat.div_le_div_right huv
      have h4 := hbits e hje (by omega)
      omega
  by_cases hjr : j ≤ r
  · exact key (r - j) j (by omega) le_rfl
  · have : 2 ^ r ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]

/-- Bit `j` of the potential `D`. -/
def bitOf (D : (X → Bool) → ℕ) (j : ℕ) (x : X → Bool) : Bool := decide (D x / 2 ^ j % 2 = 1)

/-- The variables and the negated bits `≥ j` of `D` (the other slots read the constant `1`). -/
def bitSubst (D : (X → Bool) → ℕ) (r j : ℕ) : X ⊕ Fin r → (X → Bool) → Bool
  | .inl i => fun x => x i
  | .inr q => if j ≤ q.val then (fun x => !bitOf D q x) else fun _ => true

theorem bitSubst_le {D : (X → Bool) → ℕ} {r j : ℕ} {x y : X → Bool}
    (h : ∀ z, bitSubst D r j z x = true → bitSubst D r j z y = true) :
    Le x y ∧ ∀ q, j ≤ q → q < r → D y / 2 ^ q % 2 = 1 → D x / 2 ^ q % 2 = 1 := by
  refine ⟨fun i hi => h (.inl i) hi, fun q hjq hqr hy => ?_⟩
  have := h (.inr ⟨q, hqr⟩)
  simp only [bitSubst, hjq, ite_true, bitOf, hy, decide_true, Bool.not_true] at this
  by_contra hx
  exact absurd (this (by simp [hx])) (by simp)

/-- **Markov's theorem, constructive direction (potential form).** If `D` is monotone with
values `< 2^r` and `φ` is monotone on comparable pairs with equal `D`, then `φ` has a circuit
with exactly `r` NOT gates: compute the bits of `D` from the top, each one by monotone gates
from the inputs and the negations of the bits above it, and negate it. -/
theorem markov_construct [Fintype X] (D : (X → Bool) → ℕ) (r : ℕ) (hD : ∀ x, D x < 2 ^ r)
    (hDm : ∀ x y, Le x y → D x ≤ D y) (φ : (X → Bool) → Bool)
    (hφ : ∀ x y, Le x y → D x = D y → φ x = true → φ y = true) :
    ∃ l, NSeq l r ∧ φ ∈ l := by
  have H : ∀ c ≤ r, ∃ l, NSeq l c ∧ (fun _ => true) ∈ l ∧ (∀ i : X, (fun x => x i) ∈ l) ∧
      ∀ q, r - c ≤ q → q < r → (fun x => !bitOf D q x) ∈ l := by
    intro c
    induction c with
    | zero =>
      intro _
      obtain ⟨l, hl, ht, hv⟩ := vars_prog (X := X)
      exact ⟨l, hl.nseq, ht, hv, fun q h1 h2 => by omega⟩
    | succ c ih =>
      intro hc
      obtain ⟨l, hl, ht, hv, hb⟩ := ih (by omega)
      have hσ : ∀ z, bitSubst D r (r - c) z ∈ l := by
        rintro (i | q)
        · exact hv i
        · simp only [bitSubst]
          split_ifs with hq
          · exact hb q hq q.2
          · exact ht
      obtain ⟨l', hl', hsub, hφ'⟩ := hl.extend (bitSubst D r (r - c)) hσ (bitOf D (r - (c + 1)))
        (by
          intro x y hxy hx
          obtain ⟨hle, hbits⟩ := bitSubst_le hxy
          have heq := div_eq_of_bits (hDm x y hle) (hD y) hbits
          have h2 : ∀ w : ℕ, w / 2 ^ (r - c) = w / 2 ^ (r - (c + 1)) / 2 := fun w => by
            rw [show r - c = r - (c + 1) + 1 by omega, pow_succ, Nat.div_div_eq_div_mul]
          rw [h2, h2] at heq
          have h3 : D x / 2 ^ (r - (c + 1)) ≤ D y / 2 ^ (r - (c + 1)) :=
            Nat.div_le_div_right (hDm x y hle)
          simp only [bitOf, decide_eq_true_eq] at hx ⊢
          omega)
      refine ⟨_, hl'.neg hφ', List.mem_cons_of_mem _ (hsub _ ht),
        fun i => List.mem_cons_of_mem _ (hsub _ (hv i)), fun q hq hqr => ?_⟩
      rcases Nat.lt_or_ge q (r - c) with hlt | hge
      · have : q = r - (c + 1) := by omega
        subst this
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hsub _ (hb q hge hqr))
  obtain ⟨l, hl, ht, hv, hb⟩ := H r le_rfl
  have hσ : ∀ z, bitSubst D r 0 z ∈ l := by
    rintro (i | q)
    · exact hv i
    · simp only [bitSubst, Nat.zero_le, ite_true]
      exact hb q (by omega) q.2
  obtain ⟨l', hl', -, hφ'⟩ := hl.extend (bitSubst D r 0) hσ φ (by
    intro x y hxy hx
    obtain ⟨hle, hbits⟩ := bitSubst_le hxy
    have heq := div_eq_of_bits (hDm x y hle) (hD y) hbits
    simp only [pow_zero, Nat.div_one] at heq
    exact hφ x y hle heq hx)
  exact ⟨l', hl', hφ'⟩

/-- **Markov's theorem, potential form.** `φ` has a circuit with at most `r` NOT gates iff
there is a monotone `D : inputs → [0, 2^r)` such that `φ` is monotone on comparable pairs with
equal `D`. (For `⇒`, `D = 2^k - 1 - notVal zs`, the complement of the NOT vector.) -/
theorem markov_potential_iff [Fintype X] (φ : (X → Bool) → Bool) (r : ℕ) :
    (∃ s, HasNegCircuit φ s r) ↔ ∃ D : (X → Bool) → ℕ, (∀ x, D x < 2 ^ r) ∧
      (∀ x y, Le x y → D x ≤ D y) ∧ ∀ x y, Le x y → D x = D y → φ x = true → φ y = true := by
  constructor
  · rintro ⟨s, l, k, hl, hφ, -, hk⟩
    obtain ⟨zs, hz, hlen⟩ := hl.nseqZ
    have h2 : 2 ^ k ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hk
    have h1 : ∀ x, notVal zs x < 2 ^ k := fun x => hlen ▸ notVal_lt zs x
    refine ⟨fun x => 2 ^ k - 1 - notVal zs x, fun x => ?_, fun x y hxy => ?_,
      fun x y hxy hD => ?_⟩
    · have := h1 x; dsimp only; omega
    · have := hz.lex.1 x y hxy; dsimp only; omega
    · have := h1 x
      have := h1 y
      dsimp only at hD
      exact hz.lex.2 φ hφ x y hxy (by omega)
  · rintro ⟨D, hD, hDm, hφ⟩
    obtain ⟨l, hl, hφl⟩ := markov_construct D r hD hDm φ hφ
    exact ⟨l.length, l, r, hl, hφl, le_rfl, le_rfl⟩

end Markov

/-! ## Kardeş's Lemma 6.2 -/

section Kardes

variable {X : Type} [DecidableEq X] [Fintype X]

/-- Hamming weight `|x|`. -/
def weight (x : X → Bool) : ℕ := (univ.filter fun i => x i = true).card

theorem weight_le_card (x : X → Bool) : weight x ≤ Fintype.card X := card_filter_le _ _

/-- Turning off one coordinate of an input of weight `i + 1` gives a smaller input of weight
`i`. -/
theorem exists_le_weight_pred {x : X → Bool} {i : ℕ} (hx : weight x = i + 1) :
    ∃ x', Le x' x ∧ weight x' = i := by
  have hpos : 0 < (univ.filter fun i => x i = true).card := by unfold weight at hx; omega
  obtain ⟨j, hj⟩ := Finset.card_pos.1 hpos
  refine ⟨Function.update x j false, fun i hi => ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij; simp at hi
    · simpa [Function.update_apply, hij] using hi
  · have : (univ.filter fun i => Function.update x j false i = true) =
        (univ.filter fun i => x i = true).erase j := by
      ext i
      by_cases hij : i = j
      · subst hij; simp
      · simp [Function.update_apply, hij]
    unfold weight at hx ⊢
    rw [this, card_erase_of_mem hj]
    omega

/-- An input of weight exactly `a ≤ |X|`. -/
theorem exists_weight_eq {a : ℕ} (ha : a ≤ Fintype.card X) : ∃ x : X → Bool, weight x = a := by
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (univ : Finset X)) (by simpa using ha)
  refine ⟨fun i => decide (i ∈ S), ?_⟩
  unfold weight
  rw [← hS]
  congr 1
  ext i
  simp

/-- **Kardeş's function** `F_{h,a}`: the parity `[|x| even]` on the layers `|x| ≤ a`, and `h`
above. -/
def kardesFn (a : ℕ) (h : (X → Bool) → Bool) (x : X → Bool) : Bool :=
  if weight x ≤ a then decide (weight x % 2 = 0) else h x

theorem kardesFn_low (a : ℕ) (h : (X → Bool) → Bool) (x : X → Bool) (hx : weight x ≤ a) :
    kardesFn a h x = true ↔ weight x % 2 = 0 := by
  simp [kardesFn, hx]

theorem kardesFn_high (a : ℕ) (h : (X → Bool) → Bool) (x : X → Bool) (hx : a < weight x) :
    kardesFn a h x = h x := by
  simp [kardesFn, Nat.not_le.2 hx]

/-- **Counting decreases.** Let `F` be an entry of a program with NOT outputs `zs`, with
`F x = [|x| even]` on the layers `|x| ≤ a`. Along a chain from `0` to `x` the function drops
`min ⌈|x|/2⌉ ⌈a/2⌉` times, and the NOT vector drops with it:
`notVal zs x + min ⌈|x|/2⌉ ⌈a/2⌉ < 2 ^ |zs|`. -/
theorem NSeqZ.parity_potential {l zs : List ((X → Bool) → Bool)} (h : NSeqZ l zs)
    {F : (X → Bool) → Bool} (hF : F ∈ l) (a : ℕ)
    (hpar : ∀ x, weight x ≤ a → (F x = true ↔ weight x % 2 = 0)) (x : X → Bool) :
    notVal zs x + min ((weight x + 1) / 2) ((a + 1) / 2) < 2 ^ zs.length := by
  suffices H : ∀ i, ∀ x : X → Bool, weight x = i →
      notVal zs x + min ((i + 1) / 2) ((a + 1) / 2) < 2 ^ zs.length from H _ x rfl
  intro i
  induction i with
  | zero => intro x _; simpa using notVal_lt zs x
  | succ i ih =>
    intro x hx
    obtain ⟨x', hle, hx'⟩ := exists_le_weight_pred hx
    have h1 := ih x' hx'
    have h2 := h.lex.1 x' x hle
    by_cases hdrop : i + 1 ≤ a ∧ i % 2 = 0
    · have hF' : F x' = true := (hpar x' (by omega)).2 (by omega)
      have hFx : F x = false := by
        cases hFx : F x
        · rfl
        · have := (hpar x (by omega)).1 hFx; omega
      have h3 := h.lex_lt hF hle hF' hFx
      omega
    · omega

/-- **Kardeş, Lemma 6.2 (2).** Let `a = 2^(r+1) - 3` and let `F` be an entry of a program with
at most `r` NOT gates, `F x = [|x| even]` on `|x| ≤ a`. Then every NOT gate outputs `0` on every
input of weight `≥ a`. -/
theorem NSeqZ.kardes_not_zero {l zs : List ((X → Bool) → Bool)} (h : NSeqZ l zs)
    {F : (X → Bool) → Bool} (hF : F ∈ l) {r a : ℕ} (ha : a = 2 ^ (r + 1) - 3)
    (hr : zs.length ≤ r) (hpar : ∀ x, weight x ≤ a → (F x = true ↔ weight x % 2 = 0))
    (x : X → Bool) (hx : a ≤ weight x) : ∀ z ∈ zs, z x = false := by
  rw [← notVal_eq_zero]
  have h1 := h.parity_potential hF a hpar x
  have h2 : 2 ^ zs.length ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have h0 := notVal_lt zs x
  rcases Nat.eq_zero_or_pos r with hr0 | hr0
  · subst hr0
    rw [pow_zero] at h2
    omega
  · have h3 : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
    have h4 : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr0
    rw [h3] at ha
    omega

/-- **Kardeş, Lemma 6.2 (1), lower half.** If `a = 2^(r+1) - 3 ≤ |X|` and `r ≥ 1`, every
program computing a function that is `[|x| even]` on `|x| ≤ a` has at least `r` NOT gates. -/
theorem NSeqZ.kardes_not_count {l zs : List ((X → Bool) → Bool)} (h : NSeqZ l zs)
    {F : (X → Bool) → Bool} (hF : F ∈ l) {r a : ℕ} (ha : a = 2 ^ (r + 1) - 3) (hr : 1 ≤ r)
    (hn : a ≤ Fintype.card X) (hpar : ∀ x, weight x ≤ a → (F x = true ↔ weight x % 2 = 0)) :
    r ≤ zs.length := by
  obtain ⟨x, hx⟩ := exists_weight_eq hn
  have h1 := h.parity_potential hF a hpar x
  rw [hx, min_self] at h1
  have h3 : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
  have h4 : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  rw [h3] at ha
  have h5 : 2 ^ r ≤ 2 ^ zs.length := by omega
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h5

/-- **Kardeş, Lemma 6.2 (3).** Let `a = 2^(r+1) - 3`, `F x = [|x| even]` on `|x| ≤ a` and
`F = h` on `|x| > a`. If `F` has a circuit with `s` gates and at most `r` NOT gates, then for
every substitution `σ` (a subcube, parametrised by `Y`) inside the region `|x| > a`, the
restriction `h ∘ σ` has a monotone circuit with `s` gates. (Monotonicity of `h` is not
needed.) -/
theorem kardes_restrict {Y : Type} [DecidableEq Y] {F h : (X → Bool) → Bool} {r a s : ℕ}
    (ha : a = 2 ^ (r + 1) - 3)
    (hpar : ∀ x, weight x ≤ a → (F x = true ↔ weight x % 2 = 0))
    (hup : ∀ x, a < weight x → F x = h x)
    (hc : HasNegCircuit F s r) (σ : Subst X Y) (hσ : ∀ y, a < weight (σ.apply y)) :
    HasMonoCircuit (h ∘ σ.apply) s := by
  obtain ⟨l, k, hl, hF, hs, hk⟩ := hc
  obtain ⟨zs, hz, hlen⟩ := hl.nseqZ
  obtain ⟨l', hl', hlen', hmem⟩ := hz.zeroWorld
  obtain ⟨F', hF', hagree⟩ := hmem F hF
  have heq : h ∘ σ.apply = F' ∘ σ.apply := by
    funext y
    simp only [Function.comp]
    rw [← hup _ (hσ y)]
    exact hagree _ (hz.kardes_not_zero hF ha (by omega) hpar _ (hσ y).le)
  rw [heq]
  exact HasMonoCircuit.subst ⟨l', hl', hF', by omega⟩ σ

/-- Lemma 6.2 (3) for `kardesFn`. -/
theorem kardesFn_restrict {Y : Type} [DecidableEq Y] {h : (X → Bool) → Bool} {r s : ℕ}
    (hc : HasNegCircuit (kardesFn (2 ^ (r + 1) - 3) h) s r) (σ : Subst X Y)
    (hσ : ∀ y, 2 ^ (r + 1) - 3 < weight (σ.apply y)) :
    HasMonoCircuit (h ∘ σ.apply) s :=
  kardes_restrict rfl (kardesFn_low _ h) (kardesFn_high _ h) hc σ hσ

/-- Lemma 6.2 (1), lower half, for `kardesFn`: with `r ≥ 1` and `2^(r+1) - 3 ≤ |X|`, every
circuit for `kardesFn (2^(r+1) - 3) h` has at least `r` NOT gates. -/
theorem kardesFn_not_count {h : (X → Bool) → Bool} {r s k : ℕ} (hr : 1 ≤ r)
    (hn : 2 ^ (r + 1) - 3 ≤ Fintype.card X)
    (hc : HasNegCircuit (kardesFn (2 ^ (r + 1) - 3) h) s k) : r ≤ k := by
  obtain ⟨l, k', hl, hF, -, hk⟩ := hc
  obtain ⟨zs, hz, hlen⟩ := hl.nseqZ
  have := hz.kardes_not_count hF rfl hr hn (kardesFn_low _ h)
  omega


theorem weight_mono {x y : X → Bool} (h : Le x y) : weight x ≤ weight y :=
  card_le_card fun i hi => mem_filter.2 ⟨mem_univ _, h i (mem_filter.1 hi).2⟩

/-- **Kardeş, Lemma 6.2 (1), upper half.** For monotone `h` and `r ≥ 1`,
`kardesFn (2^(r+1) - 3) h` has a circuit with exactly `r` NOT gates (`markov_construct` with the
potential `D x = min ⌈|x|/2⌉ (2^r - 1)`). -/
theorem kardesFn_circuit {h : (X → Bool) → Bool} (hh : Mono h) {r : ℕ} (hr : 1 ≤ r) :
    ∃ l, NSeq l r ∧ kardesFn (2 ^ (r + 1) - 3) h ∈ l := by
  have h3 : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
  have h4 : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  refine markov_construct (fun x => min ((weight x + 1) / 2) (2 ^ r - 1)) r
    (fun x => by omega)
    (fun x y hxy => by have := weight_mono hxy; omega) _ ?_
  intro x y hxy hD hx
  have hw := weight_mono hxy
  unfold kardesFn at hx ⊢
  split_ifs at hx ⊢ <;> (try simp only [decide_eq_true_eq] at hx ⊢) <;>
    first | omega | exact hh x y hxy hx

/-- **Kardeş, Lemma 6.2 (1): `I(F) = r`.** For monotone `h`, `r ≥ 1` and `2^(r+1) - 3 ≤ |X|`,
the minimum number of NOT gates in a circuit for `kardesFn (2^(r+1) - 3) h` is exactly `r`. -/
theorem kardesFn_inversion {h : (X → Bool) → Bool} (hh : Mono h) {r : ℕ} (hr : 1 ≤ r)
    (hn : 2 ^ (r + 1) - 3 ≤ Fintype.card X) :
    (∃ s, HasNegCircuit (kardesFn (2 ^ (r + 1) - 3) h) s r) ∧
      ∀ s k, HasNegCircuit (kardesFn (2 ^ (r + 1) - 3) h) s k → r ≤ k := by
  obtain ⟨l, hl, hF⟩ := kardesFn_circuit hh hr
  exact ⟨⟨l.length, l, r, hl, hF, le_rfl, le_rfl⟩, fun s k hc => kardesFn_not_count hr hn hc⟩

end Kardes

/-! ## Instance: Andreev's polynomial function at `Fisch(n) - 2` NOT gates -/

section FischPoly

/-- Inputs: the `p²` entries of Andreev's matrix and `2^m - 1 - p²` padding coordinates (which
only add weight); `n = 2^m - 1` inputs in all when `p² ≤ 2^m - 1` (`card_fischIn`). -/
abbrev FischIn (p m : ℕ) := Ent p ⊕ Fin (2 ^ m - 1 - p ^ 2)

variable {p : ℕ} [Fact p.Prime]

/-- **The function** `F` on `n = 2^m - 1` inputs: `[|x| even]` on the layers
`|x| ≤ 2^(m-1) - 3`, Andreev's `polyFn p t` of the matrix part above. -/
def fischFn (p t m : ℕ) [Fact p.Prime] : (FischIn p m → Bool) → Bool :=
  kardesFn (2 ^ (m - 1) - 3) fun x => polyFn p t fun e => x (.inl e)

theorem card_fischIn {m : ℕ} (hpm : p ^ 2 ≤ 2 ^ m - 1) :
    Fintype.card (FischIn p m) = 2 ^ m - 1 := by
  rw [Fintype.card_sum, card_ent, Fintype.card_fin]; omega

/-- Fischer's negation count `⌈log₂ (n + 1)⌉` of `n = 2^m - 1` is `m`. -/
theorem clog_fischIn {m : ℕ} (hpm : p ^ 2 ≤ 2 ^ m - 1) :
    Nat.clog 2 (Fintype.card (FischIn p m) + 1) = m := by
  rw [card_fischIn hpm, Nat.sub_add_cancel Nat.one_le_two_pow]
  exact Nat.clog_pow 2 m (by norm_num)

/-- The subcube: padding coordinates set to `1`, matrix entries free. -/
def padSubst (p m : ℕ) : Subst (FischIn p m) (Ent p)
  | .inl e => .inl e
  | .inr _ => .inr true

theorem weight_padSubst (m : ℕ) (y : Ent p → Bool) :
    2 ^ m - 1 - p ^ 2 ≤ weight ((padSubst p m).apply y) := by
  unfold weight
  calc 2 ^ m - 1 - p ^ 2
      = ((univ : Finset (Fin (2 ^ m - 1 - p ^ 2))).map
          (Function.Embedding.inr (α := Ent p))).card := by simp
    _ ≤ _ := by
      apply card_le_card
      intro i hi
      simp only [mem_map, mem_univ, true_and] at hi
      obtain ⟨j, rfl⟩ := hi
      exact mem_filter.2 ⟨mem_univ _, rfl⟩

theorem polyFn_padSubst (t m : ℕ) :
    (fun x : FischIn p m → Bool => polyFn p t fun e => x (.inl e)) ∘ (padSubst p m).apply =
      polyFn p t := by
  funext y
  simp [Function.comp, Subst.apply, padSubst]

theorem three_le_of_sq_le {m : ℕ} (hpm : p ^ 2 ≤ 2 ^ (m - 1) + 1) : 3 ≤ m := by
  have hp2 : 4 ≤ p ^ 2 := by
    have := (Fact.out : p.Prime).two_le
    nlinarith
  by_contra hcon
  have : 2 ^ (m - 1) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- **Transfer to `Fisch(n) - 2` NOT gates.** If every monotone circuit for `polyFn p t` has at
least `S` gates and `p² ≤ 2^(m-1) + 1`, then every circuit for `fischFn p t m` (on
`n = 2^m - 1` inputs) with at most `m - 2` NOT gates has at least `S` gates. -/
theorem fisch_poly_lower (t m s S : ℕ) (hpm : p ^ 2 ≤ 2 ^ (m - 1) + 1)
    (hS : ∀ sc, HasMonoCircuit (polyFn p t) sc → S ≤ sc)
    (hc : HasNegCircuit (fischFn p t m) s (m - 2)) : S ≤ s := by
  have hm := three_le_of_sq_le hpm
  have hr : m - 1 = m - 2 + 1 := by omega
  have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ', show m - 1 + 1 = m by omega]
  have h3 : 2 ^ 2 ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hσ : ∀ y, 2 ^ (m - 2 + 1) - 3 < weight ((padSubst p m).apply y) := by
    intro y
    have h1 := weight_padSubst m y
    rw [← hr]
    omega
  unfold fischFn at hc
  rw [hr] at hc
  have := kardesFn_restrict hc (padSubst p m) hσ
  rw [polyFn_padSubst] at this
  exact hS s this

/-- **Kardeş's Theorem 6.1 with Andreev's function.** With the parameters of `poly_exp_sharp`
(`t ≥ 2`, `t ≤ 2^L`, a prime `64 t² L < p ≤ 128 t² L`) and `p² ≤ 2^(m-1) + 1`, every circuit for
`fischFn p t m` (on `n = 2^m - 1` inputs) with at most `m - 2 = Fisch(n) - 2` NOT gates has
at least `8^t / 2` gates. -/
theorem fisch_poly_sharp (t L m s : ℕ) (ht : 2 ≤ t) (hL : 2 ≤ L) (htL : t ≤ 2 ^ L)
    (hp1 : 64 * t ^ 2 * L < p) (hp2 : p ≤ 128 * t ^ 2 * L) (hpm : p ^ 2 ≤ 2 ^ (m - 1) + 1)
    (hc : HasNegCircuit (fischFn p t m) s (m - 2)) : 8 ^ t ≤ 2 * s := by
  have := fisch_poly_lower t m s ((8 ^ t + 1) / 2) hpm
    (fun sc hsc => by have := poly_exp_sharp t L sc ht hL htL hp1 hp2 hsc; omega) hc
  omega

/-- `fischFn p t m` needs at least `m - 2` NOT gates (Kardeş, Lemma 6.2 (1), lower half). -/
theorem fisch_not_count (t m s k : ℕ) (hpm : p ^ 2 ≤ 2 ^ (m - 1) + 1)
    (hc : HasNegCircuit (fischFn p t m) s k) : m - 2 ≤ k := by
  have hm := three_le_of_sq_le hpm
  have hr : m - 1 = m - 2 + 1 := by omega
  have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ', show m - 1 + 1 = m by omega]
  have h3 : 2 ^ 2 ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcard := card_fischIn (p := p) (m := m) (by omega)
  unfold fischFn at hc
  rw [hr] at hc
  exact kardesFn_not_count (by omega) (by rw [hcard, ← hr]; omega) hc


/-- `fischFn p t m` has a circuit with `m - 2` NOT gates (so the lower bounds below are not
vacuous): Kardeş, Lemma 6.2 (1), upper half. -/
theorem fisch_circuit (t m : ℕ) (hpm : p ^ 2 ≤ 2 ^ (m - 1) + 1) :
    ∃ s, HasNegCircuit (fischFn p t m) s (m - 2) := by
  have hm := three_le_of_sq_le hpm
  have hr : m - 1 = m - 2 + 1 := by omega
  have hh : Mono fun x : FischIn p m → Bool => polyFn p t fun e => x (.inl e) :=
    fun x y hxy hx => polyFn_mono t _ _ (fun e he => hxy _ he) hx
  obtain ⟨l, hl, hF⟩ := kardesFn_circuit hh (r := m - 2) (by omega)
  refine ⟨l.length, l, m - 2, hl, ?_, le_rfl, le_rfl⟩
  unfold fischFn
  rwa [hr]

/-- **Superpolynomial lower bound at `Fisch(n) - 2` NOT gates, packaged.** For every `t ≥ 2`
there are a prime `p ≤ 128 t² (log₂ t + 1)` and `m ≥ 3` such that the function
`F = fischFn p t m` on `n = 2^m - 1 ≤ 2^16 t⁴ (log₂ t + 1)²` inputs satisfies:
* Fischer's count is `Fisch(n) = ⌈log₂ (n + 1)⌉ = m`;
* `F` has a circuit with `m - 2` NOT gates, and every circuit for `F` has at least `m - 2` NOT
  gates (`I(F) = Fisch(n) - 2`, so the bound below is not vacuous);
* every circuit for `F` with at most `Fisch(n) - 2` NOT gates has at least `8^t / 2` gates,
  i.e. `2 ^ Ω(n^(1/4) / √(log n))`.

`F` is in NP: on `|x| ≤ 2^(m-1) - 3` it is the parity of `|x|`, above it is "the `p × p`
matrix part of `x` contains the graph of a polynomial of degree `< t` over `ZMod p`" (witness:
the `t` coefficients). With `Fisch(n)` NOT gates every function has a circuit of polynomial
overhead (Fischer 1975, not formalized). -/
theorem fisch_poly_exponential (t : ℕ) (ht : 2 ≤ t) :
    ∃ p m, ∃ _ : Fact p.Prime,
      p ≤ 128 * t ^ 2 * (Nat.log 2 t + 1) ∧ 3 ≤ m ∧
      Fintype.card (FischIn p m) = 2 ^ m - 1 ∧
      2 ^ m - 1 ≤ 65536 * t ^ 4 * (Nat.log 2 t + 1) ^ 2 ∧
      Nat.clog 2 (Fintype.card (FischIn p m) + 1) = m ∧
      (∃ s, HasNegCircuit (fischFn p t m) s (m - 2)) ∧
      (∀ s k, HasNegCircuit (fischFn p t m) s k → m - 2 ≤ k) ∧
      ∀ s, HasNegCircuit (fischFn p t m) s (Nat.clog 2 (Fintype.card (FischIn p m) + 1) - 2) →
        8 ^ t ≤ 2 * s := by
  obtain ⟨p, hp, hle, -, hmono⟩ := poly_exponential_sharp t ht
  have hp2 : 4 ≤ p ^ 2 := by
    have := (Fact.out : p.Prime).two_le
    nlinarith
  set m := Nat.log 2 (p ^ 2) + 2 with hm
  have hlog : 1 ≤ Nat.log 2 (p ^ 2) := Nat.log_pos (by norm_num) (by omega)
  have hlt : p ^ 2 < 2 ^ (m - 1) := by
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (p ^ 2)
    rwa [show m - 1 = (Nat.log 2 (p ^ 2)).succ by omega]
  have hpow : 2 ^ m = 4 * 2 ^ Nat.log 2 (p ^ 2) := by rw [hm, pow_add]; ring
  have hle2 : 2 ^ Nat.log 2 (p ^ 2) ≤ p ^ 2 := Nat.pow_log_le_self 2 (by omega)
  have hpm : p ^ 2 ≤ 2 ^ (m - 1) + 1 := by omega
  have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ', show m - 1 + 1 = m by omega]
  have hcard : p ^ 2 ≤ 2 ^ m - 1 := by omega
  refine ⟨p, m, hp, hle, three_le_of_sq_le hpm, card_fischIn hcard, ?_, clog_fischIn hcard,
    fisch_circuit t m hpm, fun s k hc => fisch_not_count t m s k hpm hc, fun s hc => ?_⟩
  · have hsq : p ^ 2 ≤ (128 * t ^ 2 * (Nat.log 2 t + 1)) ^ 2 := Nat.pow_le_pow_left hle 2
    have : (128 * t ^ 2 * (Nat.log 2 t + 1)) ^ 2 * 4 = 65536 * t ^ 4 * (Nat.log 2 t + 1) ^ 2 := by
      ring
    omega
  · rw [clog_fischIn hcard] at hc
    have := fisch_poly_lower t m s ((8 ^ t + 1) / 2) hpm
      (fun sc hsc => by have := hmono sc hsc; omega) hc
    omega

end FischPoly

end MonoCircuit

/-! # A restricted last-negation lower bound for FischPoly

A NOT input is given by a table of monotone functions of the primary inputs.
A selector determined by the previous NOT values chooses the entry. A gate at
position i (starting at 0) using a table of size 2^d saves i - d bits. In a
syntactic circuit one can use the d earlier NOT outputs reaching the gate
through AND/OR gates only. We work with semantic tables or programs computing
NOT inputs. We do not extract wiring from the extensional NSeqZ relation.

* NotProfile.rank gives a monotone rank with at most M levels, where
  2 M 2^g ≤ 2^r (2^g + 1) for r NOTs and g saved bits in total. Equal ranks
  at comparable inputs force equality of every NOT value.
* fisch_profile_sharp retains the monotone lower bound with m - 1 NOTs
  if M ≤ 2^(m-2), in particular when the profile saves at least m - 1 bits.
* fisch_parallel_three_sharp constructs the tables from a program computing
  the last three NOT inputs with the prefix NOTs. No unrestricted bound is claimed.
-/

namespace MonoCircuit

open Finset

set_option linter.unusedSectionVars false

variable {X : Type} [DecidableEq X]

/-- The order on the list is newest first, as in NSeqZ. The selector may be
any function of the previous NOT outputs, with no monotonicity requirement. -/
inductive NotProfile : List ((X → Bool) → Bool) → ℕ → ℕ → Prop
  | nil : NotProfile [] 0 1
  | step {zs : List ((X → Bool) → Bool)} {g M d u : ℕ} {z : (X → Bool) → Bool}
      (prev : NotProfile zs g M) (len : zs.length = d + u)
      (key : (X → Bool) → Fin (2 ^ d))
      (tab : (X → Bool) → Fin (2 ^ d) → Bool)
      (dep : ∀ x y, (∀ a ∈ zs, a x = a y) → key x = key y)
      (mono : ∀ x y, Le x y → Le (tab x) (tab y))
      (eval : ∀ x, z x = !(tab x (key x))) :
      NotProfile (z :: zs) (g + u) (if u = 0 then 2 * M else M + 2 ^ d)

private theorem profile_add_bound (M g d u : ℕ) (hu : 1 ≤ u)
    (ih : 2 * M * 2 ^ g ≤ 2 ^ (d + u) * (2 ^ g + 1)) :
    2 * (M + 2 ^ d) * 2 ^ (g + u) ≤ 2 ^ (d + u + 1) * (2 ^ (g + u) + 1) := by
  have ha : 1 ≤ 2 ^ g := Nat.one_le_two_pow
  have hb : 2 ^ 1 ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) hu
  have h : 2 ^ u * (2 ^ g + 1) + 2 * 2 ^ g ≤ 2 * (2 ^ g * 2 ^ u + 1) := by
    nlinarith
  rw [pow_add 2 d u] at ih
  calc
    _ = (2 * M * 2 ^ g) * 2 ^ u + 2 ^ d * 2 ^ u * (2 * 2 ^ g) := by
      rw [pow_add 2 g u]; ring
    _ ≤ (2 ^ d * 2 ^ u * (2 ^ g + 1)) * 2 ^ u + 2 ^ d * 2 ^ u * (2 * 2 ^ g) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ ih) (le_refl _)
    _ = 2 ^ d * 2 ^ u * (2 ^ u * (2 ^ g + 1) + 2 * 2 ^ g) := by ring
    _ ≤ 2 ^ d * 2 ^ u * (2 * (2 ^ g * 2 ^ u + 1)) := Nat.mul_le_mul_left _ h
    _ = _ := by rw [pow_succ, pow_add 2 d u, pow_add 2 g u]; ring

private theorem eq_of_same_weight {Y : Type} [Fintype Y] [DecidableEq Y]
    {x y : Y → Bool} (hle : Le x y) (hw : weight x = weight y) : x = y := by
  have hsub : (univ.filter fun i => x i = true) ⊆ (univ.filter fun i => y i = true) :=
    fun i hi => mem_filter.2 ⟨mem_univ _, hle i (mem_filter.1 hi).2⟩
  have he := Finset.eq_of_subset_of_card_le hsub hw.ge
  funext i
  have hi : x i = true ↔ y i = true := by
    simpa using (Finset.ext_iff.1 he i)
  cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at hi ⊢

/-- At a full table double the rank. At a smaller table add its Hamming weight.
The second construction charges a fixed table entry at most once on a chain. -/
theorem NotProfile.rank {zs : List ((X → Bool) → Bool)} {g M : ℕ} (h : NotProfile zs g M) :
    ∃ R : (X → Bool) → ℕ,
      2 * M * 2 ^ g ≤ 2 ^ zs.length * (2 ^ g + 1) ∧ (∀ x, R x < M) ∧
      ∀ x y, Le x y → R x ≤ R y ∧ (R x = R y → ∀ a ∈ zs, a x = a y) := by
  induction h with
  | nil => exact ⟨fun _ => 0, by simp, by simp, by simp⟩
  | @step zs g M d u z _ len key tab dep mono ev ih =>
    obtain ⟨R, bound, lt, step⟩ := ih
    rcases Nat.eq_zero_or_pos u with hu | hu
    · subst u
      rw [ite_eq_left (rfl : (0 : ℕ) = 0)]
      refine ⟨fun x => 2 * R x + (tab x (key x)).toNat, ?_, ?_, ?_⟩
      · rw [List.length_cons, Nat.add_zero, pow_succ]
        linarith
      · intro x
        dsimp only
        have := lt x
        have := Bool.toNat_le (tab x (key x))
        omega
      · intro x y hxy
        dsimp only
        obtain ⟨hle, he⟩ := step x y hxy
        have bx := Bool.toNat_le (tab x (key x))
        rcases lt_or_eq_of_le hle with hlt | hr
        · exact ⟨by omega, fun hbad => by omega⟩
        have hz := he hr
        have hk := dep x y hz
        have hm := mono x y hxy (key y)
        have hm' : (tab x (key y)).toNat ≤ (tab y (key y)).toNat := by
          cases hx : tab x (key y) <;> cases hy : tab y (key y) <;> simp [hx, hy] at hm ⊢
        rw [hr, hk]
        refine ⟨by omega, fun heq a ha => ?_⟩
        · rcases List.mem_cons.1 ha with rfl | ha
          · have ht : (tab x (key y)).toNat = (tab y (key y)).toNat := by omega
            rw [ev, ev, hk]
            cases hx : tab x (key y) <;> cases hy : tab y (key y) <;> simp [hx, hy] at ht ⊢
          · exact hz _ ha
    · rw [ite_eq_right (Nat.ne_of_gt hu)]
      refine ⟨fun x => R x + weight (tab x), ?_, ?_, ?_⟩
      · rw [List.length_cons, len]
        rw [len] at bound
        exact profile_add_bound M g d u hu bound
      · intro x
        dsimp only
        have ht := weight_le_card (tab x)
        rw [Fintype.card_fin] at ht
        have := lt x
        omega
      · intro x y hxy
        dsimp only
        obtain ⟨hle, he⟩ := step x y hxy
        have hw := weight_mono (mono x y hxy)
        refine ⟨Nat.add_le_add hle hw, fun heq a ha => ?_⟩
        have hz := he (by omega)
        rcases List.mem_cons.1 ha with rfl | ha
        · have ht := eq_of_same_weight (mono x y hxy) (by omega)
          rw [ev, ev, ht, dep x y hz]
        · exact hz _ ha

private theorem eq_notVal_of_agree {zs : List ((X → Bool) → Bool)} {x y : X → Bool}
    (h : ∀ a ∈ zs, a x = a y) : notVal zs x = notVal zs y := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    rw [notVal, notVal, h z List.mem_cons_self, ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

/-- Freeze at the observed vector, which can contain ones. Adapted from
NSeqZ.zeroWorld in FischPoly. -/
theorem NSeqZ.freezeAt {l zs : List ((X → Bool) → Bool)} (h : NSeqZ l zs) (b : X → Bool) :
    ∃ l', MonoSeq l' ∧ l'.length = l.length ∧
      ∀ f ∈ l, ∃ f' ∈ l', ∀ x, (∀ z ∈ zs, z x = z b) → f x = f' x := by
  induction h with
  | nil => exact ⟨[], .nil, rfl, fun f hf => by cases hf⟩
  | @var l zs i _ ih =>
    obtain ⟨l', hl', hlen, hmem⟩ := ih
    refine ⟨(fun x => x i) :: l', hl'.var i, by simp [hlen], fun f hf => ?_⟩
    rcases List.mem_cons.1 hf with rfl | hf
    · exact ⟨_, List.mem_cons_self, fun _ _ => rfl⟩
    · obtain ⟨f', hf', hagree⟩ := hmem f hf
      exact ⟨f', List.mem_cons_of_mem _ hf', hagree⟩
  | @const l zs b _ ih =>
    obtain ⟨l', hl', hlen, hmem⟩ := ih
    refine ⟨(fun _ => b) :: l', hl'.const b, by simp [hlen], fun f hf => ?_⟩
    rcases List.mem_cons.1 hf with rfl | hf
    · exact ⟨_, List.mem_cons_self, fun _ _ => rfl⟩
    · obtain ⟨f', hf', hagree⟩ := hmem f hf
      exact ⟨f', List.mem_cons_of_mem _ hf', hagree⟩
  | @and l zs f g _ hf hg ih =>
    obtain ⟨l', hl', hlen, hmem⟩ := ih
    obtain ⟨f', hf', hfa⟩ := hmem f hf
    obtain ⟨g', hg', hga⟩ := hmem g hg
    refine ⟨(fun x => f' x && g' x) :: l', hl'.and hf' hg', by simp [hlen], fun f₀ hf₀ => ?_⟩
    rcases List.mem_cons.1 hf₀ with rfl | hf₀
    · exact ⟨_, List.mem_cons_self, fun x hx => by simp only [hfa x hx, hga x hx]⟩
    · obtain ⟨f₀', hf₀', hagree⟩ := hmem f₀ hf₀
      exact ⟨f₀', List.mem_cons_of_mem _ hf₀', hagree⟩
  | @or l zs f g _ hf hg ih =>
    obtain ⟨l', hl', hlen, hmem⟩ := ih
    obtain ⟨f', hf', hfa⟩ := hmem f hf
    obtain ⟨g', hg', hga⟩ := hmem g hg
    refine ⟨(fun x => f' x || g' x) :: l', hl'.or hf' hg', by simp [hlen], fun f₀ hf₀ => ?_⟩
    rcases List.mem_cons.1 hf₀ with rfl | hf₀
    · exact ⟨_, List.mem_cons_self, fun x hx => by simp only [hfa x hx, hga x hx]⟩
    · obtain ⟨f₀', hf₀', hagree⟩ := hmem f₀ hf₀
      exact ⟨f₀', List.mem_cons_of_mem _ hf₀', hagree⟩
  | @neg l zs f _ hf ih =>
    obtain ⟨l', hl', hlen, hmem⟩ := ih
    refine ⟨(fun _ => !f b) :: l', hl'.const (!f b), by simp [hlen], fun f₀ hf₀ => ?_⟩
    rcases List.mem_cons.1 hf₀ with rfl | hf₀
    · exact ⟨_, List.mem_cons_self, fun x hx => hx _ List.mem_cons_self⟩
    · obtain ⟨f₀', hf₀', hagree⟩ := hmem f₀ hf₀
      exact ⟨f₀', List.mem_cons_of_mem _ hf₀', fun x hx =>
        hagree x fun z hz => hx z (List.mem_cons_of_mem _ hz)⟩

section Parity

variable [Fintype X]

private theorem profile_parity {l zs : List ((X → Bool) → Bool)} (h : NSeqZ l zs)
    {F : (X → Bool) → Bool} (hF : F ∈ l) (a : ℕ)
    (hpar : ∀ x, weight x ≤ a → (F x = true ↔ weight x % 2 = 0))
    (R : (X → Bool) → ℕ)
    (step : ∀ x y, Le x y → R x ≤ R y ∧ (R x = R y → ∀ z ∈ zs, z x = z y))
    (x : X → Bool) : min ((weight x + 1) / 2) ((a + 1) / 2) ≤ R x := by
  suffices H : ∀ i, ∀ x : X → Bool, weight x = i →
      min ((i + 1) / 2) ((a + 1) / 2) ≤ R x from H _ x rfl
  intro i
  induction i with
  | zero => intro x _; omega
  | succ i ih =>
    intro x hx
    obtain ⟨x', hle, hx'⟩ := exists_le_weight_pred hx
    have h1 := ih x' hx'
    obtain ⟨h2, he⟩ := step x' x hle
    by_cases hdrop : i + 1 ≤ a ∧ i % 2 = 0
    · have hF' : F x' = true := (hpar x' (by omega)).2 (by omega)
      have hFx : F x = false := by
        cases hFx : F x
        · rfl
        · have := (hpar x (by omega)).1 hFx; omega
      have hne : R x' ≠ R x := fun e =>
        (h.lex_lt hF hle hF' hFx).ne (eq_notVal_of_agree (he e)).symm
      omega
    · omega

/-- For r + 1 NOTs, parity uses up any budget of at most 2^r levels. -/
theorem NotProfile.high {l zs : List ((X → Bool) → Bool)} {g M r : ℕ}
    (hg : NotProfile zs g M) (hr : zs.length = r + 1) (hs : M ≤ 2 ^ r ∨ r + 1 ≤ g)
    (h : NSeqZ l zs) {F : (X → Bool) → Bool} (hF : F ∈ l)
    (hpar : ∀ x, weight x ≤ 2 ^ (r + 1) - 3 → (F x = true ↔ weight x % 2 = 0))
    {x : X → Bool} (hx : 2 ^ (r + 1) - 3 ≤ weight x) :
    ∀ z ∈ zs, z x = z (fun _ => true) := by
  obtain ⟨R, bound, lt, step⟩ := hg.rank
  rw [hr, pow_succ] at bound
  have hm : M ≤ 2 ^ r := by
    rcases hs with hbudget | hs
    · exact hbudget
    have hp : 2 ^ (r + 1) ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hs
    rw [pow_succ] at hp
    by_contra! hcon
    have hmul := Nat.mul_le_mul_right (2 ^ g) (show 2 ^ r + 1 ≤ M by omega)
    have hpos : 0 < 2 ^ g := by positivity
    linarith
  have hl := profile_parity h hF _ hpar R step x
  have hu := lt (fun _ => true)
  have he := step x (fun _ => true) (fun _ _ => rfl)
  have hpow : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  rw [pow_succ] at hl hx
  exact he.2 (by omega)

end Parity

private theorem fisch_of_high {p : ℕ} [Fact p.Prime] (t L m : ℕ)
    (ht : 2 ≤ t) (hL : 2 ≤ L) (htL : t ≤ 2 ^ L)
    (hp1 : 64 * t ^ 2 * L < p) (hp2 : p ≤ 128 * t ^ 2 * L)
    (hpm : p ^ 2 ≤ 2 ^ (m - 1) + 1)
    {l zs : List ((FischIn p m → Bool) → Bool)}
    (h : NSeqZ l zs) (hF : fischFn p t m ∈ l)
    (hhigh : ∀ x, 2 ^ (m - 1) - 3 ≤ weight x → ∀ z ∈ zs, z x = z (fun _ => true)) :
    8 ^ t ≤ 2 * l.length := by
  have hm := three_le_of_sq_le hpm
  have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ', show m - 1 + 1 = m by omega]
  have h3 : 2 ^ 2 ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hσ : ∀ y, 2 ^ (m - 1) - 3 < weight ((padSubst p m).apply y) := by
    intro y
    have h1 := weight_padSubst m y
    omega
  let H := fun x : FischIn p m → Bool => polyFn p t fun e => x (.inl e)
  obtain ⟨l', hl', hlen, hmem⟩ := h.freezeAt (fun _ => true)
  obtain ⟨F', hF', hagree⟩ := hmem _ hF
  have heq : H ∘ (padSubst p m).apply = F' ∘ (padSubst p m).apply := by
    funext y
    simp only [Function.comp]
    have hfix := hhigh _ (hσ y).le
    exact (kardesFn_high _ H _ (hσ y)).symm.trans (hagree _ hfix)
  have hc : HasMonoCircuit (H ∘ (padSubst p m).apply) l.length := by
    rw [heq]
    exact HasMonoCircuit.subst ⟨l', hl', hF', by omega⟩ _
  change HasMonoCircuit ((fun x : FischIn p m → Bool =>
    polyFn p t fun e => x (.inl e)) ∘ (padSubst p m).apply) l.length at hc
  rw [polyFn_padSubst] at hc
  exact poly_exp_sharp t _ _ ht hL htL hp1 hp2 hc

/-- Exponential lower bound at m - 1 NOTs under an explicit profile condition.
Size counts all entries of the given straight-line program. -/
theorem fisch_profile_sharp {p : ℕ} [Fact p.Prime] (t L m : ℕ)
    (ht : 2 ≤ t) (hL : 2 ≤ L) (htL : t ≤ 2 ^ L)
    (hp1 : 64 * t ^ 2 * L < p) (hp2 : p ≤ 128 * t ^ 2 * L)
    (hpm : p ^ 2 ≤ 2 ^ (m - 1) + 1)
    {l zs : List ((FischIn p m → Bool) → Bool)} {g M : ℕ}
    (h : NSeqZ l zs) (hF : fischFn p t m ∈ l)
    (hn : zs.length = m - 1) (hg : NotProfile zs g M) (hs : M ≤ 2 ^ (m - 2) ∨ m - 1 ≤ g) :
    8 ^ t ≤ 2 * l.length := by
  have hm := three_le_of_sq_le hpm
  have hr : m - 1 = m - 2 + 1 := by omega
  apply fisch_of_high t L m ht hL htL hp1 hp2 hpm h hF
  intro x hx
  rw [hr] at hx
  let H := fun x : FischIn p m → Bool => polyFn p t fun e => x (.inl e)
  have hpar : ∀ x, weight x ≤ 2 ^ (m - 2 + 1) - 3 →
      (fischFn p t m x = true ↔ weight x % 2 = 0) := by
    rw [← hr]
    exact kardesFn_low _ H
  exact hg.high (hn.trans hr) (by omega) h hF hpar hx

/-- A program computing a prospective NOT input with just the outputs in zs
yields a table indexed by their binary value. The current program can already
have u more NOTs. Extend each fibre monotonically by upward closure. No bound
on the size of these auxiliary tables is needed for the rank argument. -/
theorem NSeqZ.profileStep {l zs ys : List ((X → Bool) → Bool)} {f : (X → Bool) → Bool}
    {g M u : ℕ} (h : NSeqZ l zs) (hf : f ∈ l) (prev : NotProfile ys g M)
    (sub : ∀ a ∈ zs, a ∈ ys) (len : ys.length = zs.length + u) :
    NotProfile ((fun x => !f x) :: ys) (g + u)
      (if u = 0 then 2 * M else M + 2 ^ zs.length) := by
  classical
  let tab : (X → Bool) → Fin (2 ^ zs.length) → Bool := fun x k =>
    decide (∃ w, Le w x ∧ notVal zs w = k.val ∧ f w = true)
  refine NotProfile.step prev len (fun x => ⟨notVal zs x, notVal_lt zs x⟩) tab ?_ ?_ ?_
  · intro x y he
    exact Fin.ext (eq_notVal_of_agree (fun a ha => he a (sub a ha)))
  · intro x y hxy k hk
    simp only [tab, decide_eq_true_eq] at hk ⊢
    obtain ⟨w, hw, hv, hwf⟩ := hk
    exact ⟨w, fun i hi => hxy i (hw i hi), hv, hwf⟩
  · intro x
    have e : tab x ⟨notVal zs x, notVal_lt zs x⟩ = f x := by
      apply Bool.eq_iff_iff.2
      simp only [tab, decide_eq_true_eq]
      constructor
      · rintro ⟨w, hw, hv, hwf⟩
        exact h.lex.2 f hf w x hw hv hwf
      · exact fun hx => ⟨x, fun _ hi => hi, rfl, hx⟩
    exact congrArg Bool.not e.symm

/-- Every program admits the full profile, using all prior NOTs at each step. -/
theorem NSeqZ.fullProfile {l zs : List ((X → Bool) → Bool)} (h : NSeqZ l zs) :
    NotProfile zs 0 (2 ^ zs.length) := by
  induction h with
  | nil => exact .nil
  | var _ _ ih => exact ih
  | const _ _ ih => exact ih
  | and _ _ _ ih => exact ih
  | or _ _ _ ih => exact ih
  | neg h hf ih =>
    rw [List.length_cons, pow_succ']
    exact h.profileStep (u := 0) hf ih (fun _ ha => ha) rfl

/-- If three NOT inputs are all available before the first of the three
inversions, together they multiply the prefix budget by four. -/
theorem NSeqZ.parallelThreeProfile {l zs : List ((X → Bool) → Bool)}
    {a b c : (X → Bool) → Bool} (h : NSeqZ l zs) (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l) :
    NotProfile ((fun x => !c x) :: (fun x => !b x) :: (fun x => !a x) :: zs)
      3 (2 ^ (zs.length + 2)) := by
  have h₁ := h.profileStep (u := 0) ha h.fullProfile (fun _ hz => hz) rfl
  have h₂ := h.profileStep (u := 1) hb h₁ (fun _ hz => List.mem_cons_of_mem _ hz) rfl
  have h₃ := h.profileStep (u := 2) hc h₂
    (fun _ hz => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)) rfl
  rw [show 2 ^ (zs.length + 2) = 2 * 2 ^ zs.length + 2 ^ zs.length + 2 ^ zs.length by
    rw [pow_add]; ring]
  exact h₃

/-- Last-negation lower bound with three parallel final NOTs. Their inputs
a, b, c must be computable from a common program using just the prefix NOTs.
Only the length of the circuit computing FischPoly is charged. -/
theorem fisch_parallel_three_sharp {p : ℕ} [Fact p.Prime] (t L m : ℕ)
    (ht : 2 ≤ t) (hL : 2 ≤ L) (htL : t ≤ 2 ^ L)
    (hp1 : 64 * t ^ 2 * L < p) (hp2 : p ≤ 128 * t ^ 2 * L)
    (hpm : p ^ 2 ≤ 2 ^ (m - 1) + 1)
    {l pre zs : List ((FischIn p m → Bool) → Bool)} {a b c : (FischIn p m → Bool) → Bool}
    (hpre : NSeqZ pre zs) (ha : a ∈ pre) (hb : b ∈ pre) (hc : c ∈ pre)
    (h : NSeqZ l ((fun x => !c x) :: (fun x => !b x) :: (fun x => !a x) :: zs))
    (hF : fischFn p t m ∈ l) (hn : zs.length + 3 = m - 1) :
    8 ^ t ≤ 2 * l.length := by
  refine fisch_profile_sharp t L m ht hL htL hp1 hp2 hpm h hF hn
    (hpre.parallelThreeProfile ha hb hc) (Or.inl ?_)
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-! ## Local restrictions on NOT traces

A trace consists of comparable inputs with distinct NOT vectors. The parity
prefix needs half of the full cube. It suffices to bound the number of states
on each trace, even if there is no efficient rank function. We later certify
small patterns on selected NOTs and partition a trace by the remaining bits.
-/

namespace NotTrace

variable {X : Type} [DecidableEq X]

/-- Pairwise comparable inputs with at most one representative of each NOT vector. -/
def Trace (zs : List ((X → Bool) → Bool)) (S : Finset (X → Bool)) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, Le x y ∨ Le y x) ∧
  ∀ x ∈ S, ∀ y ∈ S, notVal zs x = notVal zs y → x = y

private theorem extend {zs : List ((X → Bool) → Bool)} {S : Finset (X → Bool)}
    [DecidableEq (X → Bool)] (hs : Trace zs S) {x : X → Bool}
    (hx : ∀ y ∈ S, Le y x ∧ notVal zs x < notVal zs y) :
    Trace zs (insert x S) ∧ (insert x S).card = S.card + 1 := by
  have hn : x ∉ S := fun h => (Nat.lt_irrefl _) (hx x h).2
  refine ⟨⟨?_, ?_⟩, card_insert_of_notMem hn⟩
  · intro a hia b hib
    rcases mem_insert.1 hia with rfl | ha <;> rcases mem_insert.1 hib with rfl | hb
    · exact Or.inl (fun _ h => h)
    · exact Or.inr (hx _ hb).1
    · exact Or.inl (hx _ ha).1
    · exact hs.1 _ ha _ hb
  · intro a hia b hib he
    rcases mem_insert.1 hia with rfl | ha <;> rcases mem_insert.1 hib with rfl | hb
    · rfl
    · exact False.elim ((hx _ hb).2.ne he)
    · exact False.elim ((hx _ ha).2.ne he.symm)
    · exact hs.2 _ ha _ hb he

private theorem agree_of_value (zs : List ((X → Bool) → Bool)) (x y : X → Bool)
    (h : notVal zs x = notVal zs y) : ∀ z ∈ zs, z x = z y := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    simp only [notVal] at h
    have hx := Bool.toNat_le (z x)
    have hy := Bool.toNat_le (z y)
    intro w hw
    rcases List.mem_cons.1 hw with hwz | hw
    · subst w
      have he : (z x).toNat = (z y).toNat := by omega
      cases ha : z x <;> cases hb : z y <;> simp [ha, hb] at he ⊢
    · exact ih (by omega) _ hw

section Parity

variable [Fintype X]

/-- Below x, keep the input immediately before each forced parity drop. -/
private theorem before {l zs : List ((X → Bool) → Bool)} (h : NSeqZ l zs)
    {F : (X → Bool) → Bool} (hF : F ∈ l) (a : ℕ)
    (hpar : ∀ x, weight x ≤ a → (F x = true ↔ weight x % 2 = 0))
    (x : X → Bool) :
    ∃ S, Trace zs S ∧ (∀ y ∈ S, Le y x ∧ notVal zs x < notVal zs y) ∧
      min ((weight x + 1) / 2) ((a + 1) / 2) ≤ S.card := by
  classical
  suffices H : ∀ i, ∀ x : X → Bool, weight x = i →
      ∃ S, Trace zs S ∧ (∀ y ∈ S, Le y x ∧ notVal zs x < notVal zs y) ∧
        min ((i + 1) / 2) ((a + 1) / 2) ≤ S.card from H _ x rfl
  intro i
  induction i with
  | zero =>
    intro x _
    exact ⟨∅, by simp [Trace], by simp, by omega⟩
  | succ i ih =>
    intro x hx
    obtain ⟨w, hw, hw'⟩ := exists_le_weight_pred hx
    obtain ⟨S, hs, hS, hcard⟩ := ih w hw'
    have hbelow : ∀ y ∈ S, Le y x ∧ notVal zs x < notVal zs y := by
      intro y hy
      obtain ⟨h1, h2⟩ := hS y hy
      exact ⟨fun j hj => hw j (h1 j hj), lt_of_le_of_lt (h.lex.1 w x hw) h2⟩
    by_cases hdrop : i + 1 ≤ a ∧ i % 2 = 0
    · have hp : F w = true := (hpar w (by omega)).2 (by omega)
      have hn : F x = false := by
        cases he : F x
        · rfl
        · have := (hpar x (by omega)).1 he; omega
      obtain ⟨he, hsize⟩ := extend hs hS
      refine ⟨insert w S, he, ?_, by omega⟩
      intro y hy
      rcases mem_insert.1 hy with rfl | hy
      · exact ⟨hw, h.lex_lt hF hw hp hn⟩
      · exact hbelow y hy
    · exact ⟨S, hs, hbelow, by omega⟩

/-- A trace bound forces the vector to freeze on every upper input. -/
theorem high {l zs : List ((X → Bool) → Bool)} (h : NSeqZ l zs)
    {F : (X → Bool) → Bool} (hF : F ∈ l) {r : ℕ}
    (hpar : ∀ x, weight x ≤ 2 ^ (r + 1) - 3 → (F x = true ↔ weight x % 2 = 0))
    (bound : ∀ S, Trace zs S → S.card ≤ 2 ^ r)
    {x : X → Bool} (hx : 2 ^ (r + 1) - 3 ≤ weight x) :
    ∀ z ∈ zs, z x = z (fun _ => true) := by
  classical
  apply agree_of_value
  let top : X → Bool := fun _ => true
  have ht : Le x top := fun _ _ => rfl
  rcases lt_or_eq_of_le (h.lex.1 x top ht) with hlt | he
  · obtain ⟨S, hs, hS, hcard⟩ := before h hF _ hpar x
    obtain ⟨h1, hc1⟩ := extend hs hS
    have htop : ∀ y ∈ insert x S, Le y top ∧ notVal zs top < notVal zs y := by
      intro y hy
      refine ⟨fun _ _ => rfl, ?_⟩
      rcases mem_insert.1 hy with rfl | hy
      · exact hlt
      · exact lt_trans hlt (hS _ hy).2
    obtain ⟨h2, hc2⟩ := extend h1 htop
    have := bound _ h2
    rw [pow_succ] at hcard hx
    omega
  · exact he.symm

end Parity

/-! ### Checking local obstructions

Masks are newest first. At a gate with inputs from earlier NOTs selected
by mask p, those outputs are encoded in the higher bits x / 2 and y / 2.
On comparable inputs a rise requires some selected bit to fall. -/

/-- Test a directed transition. Bit zero is the most recent gate. -/
def passes : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | p :: ps, x, y =>
    let seen := (x / 2) &&& p
    (x % 2 == 1 || y % 2 == 0 || (seen &&& (y / 2)) != seen) &&
      passes ps (x / 2) (y / 2)

private def compatible (ps : List ℕ) (x y : ℕ) : Bool :=
  passes ps x y || passes ps y x

/-- At a leaf each group can contribute at most one element. At a split,
condition on the presence of v, discarding its conflicts if it is present. -/
private inductive Cover where
  | leaf (groups : List (List ℕ))
  | split (v : ℕ) (yes no : Cover)

private def check (ps : List ℕ) (limit : ℕ) : Cover → List ℕ → Bool
  | .leaf gs, live =>
    decide (gs.length ≤ limit) &&
      (live.all fun a => gs.any fun g => g.contains a) &&
      gs.all fun g => g.all fun a => g.all fun b => a == b || !(compatible ps a b)
  | .split v yes no, live =>
    check ps limit yes (live.filter (compatible ps v)) &&
      check ps limit no (live.filter fun a => a != v)

private theorem group_bound (gs : List (List ℕ)) (S : Finset ℕ)
    (hc : ∀ a ∈ S, ∃ g ∈ gs, a ∈ g)
    (hu : ∀ g ∈ gs, ∀ a ∈ S, a ∈ g → ∀ b ∈ S, b ∈ g → a = b) :
    S.card ≤ gs.length := by
  induction gs generalizing S with
  | nil =>
    have he : S = ∅ := by
      ext a
      simp only [notMem_empty, iff_false]
      intro ha
      obtain ⟨g, hg, _⟩ := hc a ha
      cases hg
    simp [he]
  | cons g gs ih =>
    have ht : ∀ m ∈ gs, ∀ a ∈ S, a ∈ m → ∀ b ∈ S, b ∈ m → a = b :=
      fun m hm => hu m (List.mem_cons_of_mem _ hm)
    rw [List.length_cons]
    by_cases h : ∃ a ∈ S, a ∈ g
    · obtain ⟨a, ha, hag⟩ := h
      have hh : (S.erase a).card ≤ gs.length := by
        apply ih
        · intro b hb
          obtain ⟨hne, hbs⟩ := mem_erase.1 hb
          obtain ⟨m, hm, hbm⟩ := hc b hbs
          rcases List.mem_cons.1 hm with he | hm
          · subst m
            exact False.elim (hne (hu g List.mem_cons_self b hbs hbm a ha hag))
          · exact ⟨m, hm, hbm⟩
        · exact fun m hm b hb hbm c hc' hcm =>
            ht m hm b (mem_erase.1 hb).2 hbm c (mem_erase.1 hc').2 hcm
      rw [card_erase_of_mem ha] at hh
      omega
    · have hh : S.card ≤ gs.length := by
        refine ih S ?_ ht
        intro a ha
        obtain ⟨m, hm, ham⟩ := hc a ha
        rcases List.mem_cons.1 hm with he | hm
        · subst m
          exact False.elim (h ⟨a, ha, ham⟩)
        · exact ⟨m, hm, ham⟩
      omega

private theorem check_sound {ps : List ℕ} {limit : ℕ} (c : Cover) (live : List ℕ)
    (ok : check ps limit c live = true) (S : Finset ℕ)
    (hl : ∀ a ∈ S, a ∈ live)
    (hp : ∀ a ∈ S, ∀ b ∈ S, compatible ps a b = true) : S.card ≤ limit := by
  induction c generalizing live with
  | leaf gs =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.any_eq_true, List.contains_iff_mem] at ok
    refine le_trans (group_bound gs S (fun a ha => ok.1.2 a (hl a ha)) ?_) ok.1.1
    intro g hg a ha hag b hb hbg
    have := ok.2 g hg a hag b hbg
    simpa [hp a ha b hb] using this
  | split v yes no ihy ihn =>
    rw [check, Bool.and_eq_true] at ok
    obtain ⟨hy, hn⟩ := ok
    by_cases hv : v ∈ S
    · exact ihy _ hy (fun a ha => List.mem_filter.2 ⟨hl a ha, hp v hv a ha⟩)
    · apply ihn _ hn
      intro a ha
      refine List.mem_filter.2 ⟨hl a ha, ?_⟩
      have hne : a ≠ v := fun he => hv (he ▸ ha)
      simp [hne]

private def certified (p : List ℕ × Cover) : Bool :=
  check p.1 (2 ^ (p.1.length - 1)) p.2 (List.range (2 ^ p.1.length))

/-- The comments give the three omitted pairs as indices, oldest first.
Each tuple records the masks in reverse order and a checkable upper bound. -/
private def certificates : List (List ℕ × Cover) := [
  -- 0-1  0-2  1-2
  ([0,0,0], .leaf [[0], [1,2,4], [3,5,6], [7]]),
  -- 0-1  0-2  2-3
  ([6,1,0,0], .leaf [[0], [1,2], [3,8], [4,11], [5,6,9,10], [7,12], [13,14], [15]]),
  -- 0-1  0-3  2-3
  ([2,3,0,0], .leaf [[0], [1,2], [3,8], [4,11], [5,6,9,10], [7,12], [13,14], [15]]),
  -- 0-1  1-2  2-3
  ([6,2,0,0], .leaf [[0], [1,2], [3,4], [5,6,9,10], [7,8], [11,12], [13,14], [15]]),
  -- 0-1  1-3  2-3
  ([4,3,0,0], .leaf [[0], [1,2], [3,4], [5,6,9,10], [7,8], [11,12], [13,14], [15]]),
  -- 0-2  0-3  1-3
  ([1,1,1,0], .split 3 (.leaf [[0], [1], [2], [3], [5], [7,13], [11], [15]]) (.split 7
     (.leaf [[0], [1,4], [2], [5], [6], [7], [11], [15]]) (.split 12 (.leaf [[0], [2,8],
     [4], [10], [12], [13], [14], [15]]) (.leaf [[0], [1,4], [5,8], [2,9], [10], [11,14],
     [6,13], [15]])))),
  -- 0-2  1-2  1-3
  ([5,0,1,0], .leaf [[0], [1,4], [2,5], [3,6,9,12], [7,8], [10,13], [11,14], [15]]),
  -- 0-2  1-3  2-3
  ([4,1,1,0], .split 6 (.leaf [[0], [2], [4], [6], [7], [10], [11,14], [15]]) (.split 9
     (.leaf [[0], [1,4], [5], [8], [9], [11], [13], [15]]) (.split 7 (.leaf [[0], [1,2],
     [3,4], [5], [7], [10], [11,14], [15]]) (.split 1 (.leaf [[0], [1], [3,8], [5], [10],
     [11,12], [13,14], [15]]) (.leaf [[0], [2,8], [3,4], [5], [10], [11,12], [13,14],
     [15]]))))),
  -- 0-3  1-2  1-3
  ([1,2,1,0], .split 3 (.leaf [[0], [1], [2], [3], [7], [9], [11,13], [15]]) (.split 12
     (.leaf [[0], [2,4], [6], [8], [12], [13], [14], [15]]) (.split 7 (.leaf [[0], [1,4],
     [2,5], [6], [7], [9], [11,13], [15]]) (.split 1 (.leaf [[0], [1], [2,5], [6], [9],
     [10,13], [11,14], [15]]) (.leaf [[0], [2,4], [6], [5,8], [9], [10,13], [11,14],
     [15]]))))),
  -- 0-3  1-2  2-3
  ([2,2,1,0], .split 5 (.leaf [[0], [1], [4], [5], [7], [9], [11,13], [15]]) (.split 10
     (.leaf [[0], [2,4], [6], [8], [10], [11], [14], [15]]) (.split 7 (.leaf [[0], [1,2],
     [3,4], [6], [7], [9], [11,13], [15]]) (.split 1 (.leaf [[0], [1], [3,4], [6], [9],
     [11,12], [13,14], [15]]) (.leaf [[0], [2,4], [3,8], [6], [9], [11,12], [13,14],
     [15]]))))),
  -- 0-1  0-2  3-4
  ([14,7,1,0,0], .leaf [[0], [1,2], [3], [4,17,18], [5,6,19], [7,16], [8,21,22], [9,10,20],
     [11,23], [12,27], [13,14,25,26], [15,24], [28], [29,30], [31]]),
  -- 0-1  0-3  2-4
  ([13,3,3,0,0], .leaf [[0], [1,4], [2,16], [3,6,17], [5], [7,20], [8,19,22], [9,12,18],
     [10,23], [13,21], [11,14,24], [29], [15,25,28], [26], [27,30], [31]]),
  -- 0-1  0-4  2-3
  ([7,6,3,0,0], .leaf [[0], [1,16], [2,4], [3,5], [6], [7,22], [8,17], [9,19,20],
     [10,12,18,21], [11,13,24], [14,23], [15,30], [25], [27,28], [26,29], [31]]),
  -- 0-1  1-2  3-4
  ([14,7,2,0,0], .leaf [[0], [1,2], [3], [5,6,8], [7,9,10], [4,11], [12,17,18], [13,14,19],
     [15,16], [23,24], [21,22,25,26], [20,27], [28], [29,30], [31]]),
  -- 0-1  1-3  2-4
  ([13,5,3,0,0], .leaf [[0], [1,4], [5], [3,6,8], [2,9], [10,21], [11,12,16], [14,17,20],
     [7,13], [15,18], [19,22,24], [23,25,28], [26], [27,30], [29], [31]]),
  -- 0-1  1-4  2-3
  ([11,6,3,0,0], .leaf [[0], [2,4], [6], [1,8], [3,5], [9,18,21], [7,10,12], [11,13,22],
     [14,19,20], [15,16], [17,24], [25], [23,26,28], [27,29], [30], [31]]),
  -- 0-1  2-3  2-4
  ([13,6,3,0,0], .leaf [[0], [1,4], [2,5], [3,6], [7], [8,17,20], [9,12,16], [10,13,18,21],
     [11,14,19,22], [15,23], [24], [25,28], [26,29], [27,30], [31]]),
  -- 0-1  2-3  3-4
  ([14,6,3,0,0], .leaf [[0], [1,2], [3,4], [5,6], [7], [8,17,18], [9,10,19,20], [11,12,16],
     [13,14,21,22], [15,23], [24], [25,26], [27,28], [29,30], [31]]),
  -- 0-1  2-4  3-4
  ([12,7,3,0,0], .leaf [[0], [1,2], [3,4], [5,6], [7], [8,17,18], [9,10,19,20], [11,12,16],
     [13,14,21,22], [15,23], [24], [25,26], [27,28], [29,30], [31]]),
  -- 0-2  1-2  3-4
  ([14,7,0,1,0], .leaf [[0], [1,2], [3], [4,9,10], [5,6,11], [7,8], [12,17,18], [13,14,19],
     [15,16], [20,27], [21,22,25,26], [23,24], [28], [29,30], [31]]),
  -- 0-2  1-3  2-4
  ([13,5,1,1,0], .leaf [[0], [1,4], [2,8], [3,6,9], [5,17], [10], [11,12], [7,13,16],
     [14,18,24], [15,26], [19,20], [21], [22,29], [23,25,28], [27,30], [31]]),
  -- 0-2  1-3  3-4
  ([14,5,1,1,0], .leaf [[0], [1,2], [3,8], [4,17,18], [5,6,16], [9,10], [11], [12,25,26],
     [7,13], [14,27], [15,19,24], [20], [21,22], [23,28], [29,30], [31]]),
  -- 0-2  1-4  2-3
  ([11,6,1,1,0], .split 12 (.leaf [[0], [1,8], [2,4], [3], [6], [9], [12], [13], [14], [15],
     [20], [21,28], [22], [23,30], [29], [31]]) (.split 19 (.leaf [[0], [1,8], [2], [3,10],
     [9], [11], [16], [17], [18], [19], [22], [23,28], [30], [25], [27,29], [31]]) (.split
     13 (.leaf [[0], [2,4], [6], [1,8], [3,5], [9], [13], [7,14], [15], [20], [21,28], [22],
     [23,30], [29], [31]]) (.split 14 (.leaf [[0], [1,8], [2,4], [5], [3,10], [6], [9],
     [11], [14], [15], [20], [21,28], [22], [23,30], [29], [31]]) (.split 15 (.leaf [[0],
     [1,8], [2,5], [3,4], [6], [7,10], [9], [11], [15], [20], [21,28], [22], [23,30], [29],
     [31]]) (.split 5 (.leaf [[0], [1], [4], [5], [6], [7,10], [9], [11], [20], [21,24],
     [22], [23,30], [25], [27,28], [26,29], [31]]) (.leaf [[0], [1,8], [2,4], [6,17],
     [7,16], [9], [3,10], [11], [18,20], [21,24], [22], [23,26,28], [30], [25], [27,29],
     [31]]))))))),
  -- 0-2  1-4  3-4
  ([10,7,1,1,0], .leaf [[0], [1,2], [3,8], [4,17,18], [5,6,16], [9,10], [11], [12,25,26],
     [7,14], [13,27], [15,19,24], [20], [21,22], [23,28], [29,30], [31]]),
  -- 0-3  1-2  3-4
  ([14,3,2,1,0], .leaf [[0], [1,2], [3,16], [4,9,10], [5,6,8], [7,11], [12], [13,14],
     [20,24], [15,28], [17,18], [19], [21,22,27], [23,25,26], [29,30], [31]]),
  -- 0-3  1-3  2-4
  ([13,1,3,1,0], .split 6 (.leaf [[0], [1,4], [2], [5], [6], [7], [10], [11,14], [15], [18],
     [19,22], [23], [26], [27,30], [31]]) (.split 7 (.leaf [[0], [2], [1,4], [3], [5], [7],
     [10], [11,14], [15], [18], [19,22], [23], [26], [27,30], [31]]) (.split 25 (.leaf [[0],
     [1,4], [5], [8], [9,12], [13], [16], [17,20], [21], [24], [25], [26], [27,30], [29],
     [31]]) (.split 24 (.leaf [[0], [1,4], [5], [8], [9,12], [13], [16], [17,20], [21],
     [24], [26], [27,28], [30], [29], [31]]) (.split 14 (.leaf [[0], [1,4], [2,8], [3], [5],
     [10], [9,12], [13], [14], [15], [18], [19,22], [23], [26], [27,30], [31]]) (.split 15
     (.leaf [[0], [1,4], [2,8], [3,9], [5], [10], [11,12], [13], [15], [18], [19,22], [23],
     [26], [27,30], [31]]) (.split 3 (.leaf [[0], [1], [2], [3], [5], [10], [11,12], [13],
     [18], [19,20], [21], [22,28], [23,29], [26], [27,30], [31]]) (.leaf [[0], [1,4], [2,8],
     [5], [10,17], [11,16], [9,12], [13], [18], [19,20], [21], [22,29], [23,28], [26],
     [27,30], [31]])))))))),
  -- 0-3  1-4  2-3
  ([11,2,3,1,0], .split 10 (.leaf [[0], [1,8], [2,4], [5], [6], [9], [10], [11], [14], [15],
     [18], [19,26], [22], [23,30], [27], [31]]) (.split 21 (.leaf [[0], [1,8], [4], [5,12],
     [9], [13], [16], [17], [20], [21], [22], [23,26], [30], [25], [27,29], [31]]) (.split
     11 (.leaf [[0], [2,4], [6], [1,8], [3,5], [9], [11], [7,14], [15], [18], [19,26], [22],
     [23,30], [27], [31]]) (.split 14 (.leaf [[0], [1,8], [2,4], [3], [5,12], [6], [9],
     [13], [14], [15], [18], [19,26], [22], [23,30], [27], [31]]) (.split 15 (.leaf [[0],
     [1,8], [3,4], [2,5], [6], [7,12], [9], [13], [15], [18], [19,26], [22], [23,30], [27],
     [31]]) (.split 3 (.leaf [[0], [1], [2], [3], [6], [7,12], [9], [13], [18], [19,24],
     [22], [23,30], [25], [27,28], [26,29], [31]]) (.leaf [[0], [1,8], [2,4], [6,17],
     [7,16], [9], [5,12], [13], [18,20], [19,24], [22], [23,26,28], [30], [25], [27,29],
     [31]]))))))),
  -- 0-3  1-4  2-4
  ([9,3,3,1,0], .split 14 (.leaf [[0], [1,4], [2], [5,8], [6], [9,12], [10], [13], [14],
     [15], [18], [19,22], [23,26], [27,30], [31]]) (.split 17 (.leaf [[0], [1,4], [5,8],
     [9,12], [13], [16], [17], [18], [19,22], [21], [23,26], [25], [27,30], [29], [31]])
     (.split 15 (.leaf [[0], [2], [1,4], [3,6], [5,8], [7,10], [9,12], [11], [13], [15],
     [18], [19,22], [23,26], [27,30], [31]]) (.split 3 (.split 19 (.leaf [[0], [1], [2],
     [3], [5], [7,21], [9], [11,25], [13], [18], [19], [23], [27], [29], [31]]) (.split 23
     (.leaf [[0], [1], [2], [3], [5], [7,20], [21], [9], [11,25], [13], [18], [22], [23],
     [27], [29], [31]]) (.split 21 (.leaf [[0], [1], [2], [3], [5], [9], [11,25], [13],
     [18], [20], [21], [22], [26], [27,30], [29], [31]]) (.leaf [[0], [1], [2], [3], [5],
     [7,20], [9], [11,24], [13], [18], [22], [26], [27,30], [25,28], [29], [31]])))) (.split
     7 (.leaf [[0], [1,4], [2], [5], [6], [7], [9], [11,24], [13], [18], [19,22], [23,26],
     [25,28], [27,30], [29], [31]]) (.leaf [[0], [1,4], [2,16], [5,8], [6,20], [9,12],
     [10,25], [11,24], [13], [18], [19,22], [21,28], [23,26], [27,30], [29], [31]])))))),
  -- 0-4  1-2  3-4
  ([6,7,2,1,0], .leaf [[0], [1,2], [3,16], [4,9,10], [5,6,8], [7,11], [12], [13,14],
     [20,24], [15,28], [17,18], [19], [21,22,27], [23,25,26], [29,30], [31]]),
  -- 0-4  1-3  2-4
  ([5,5,3,1,0], .split 11 (.leaf [[0], [1,4], [2,9], [3,6,8], [5], [7,13], [10], [11], [15],
     [17], [19,25], [21], [23,29], [27], [31]]) (.split 9 (.leaf [[0], [1,4], [5], [8], [9],
     [10], [13], [14], [15,18], [26], [17], [19,22,25], [21], [23,29], [27,30], [31]])
     (.split 15 (.leaf [[0], [1,4], [2,8], [3], [5], [6,12], [7,13], [10], [14], [15], [17],
     [19,25], [21], [23,29], [27], [31]]) (.split 3 (.split 23 (.leaf [[0], [1], [2], [3],
     [5], [7,12], [13], [10], [14], [17], [19], [21], [23], [26], [27,30], [31]]) (.split 13
     (.leaf [[0], [1], [2], [3], [5], [10], [12], [13], [14], [17], [19,25], [21], [26],
     [27,30], [29], [31]]) (.leaf [[0], [1], [2], [3], [5], [7,12], [10], [14], [17],
     [19,24], [21], [26], [27,30], [25,28], [29], [31]]))) (.split 7 (.leaf [[0], [1,4],
     [2], [5], [6], [7], [10], [14], [17], [19,24], [21], [23,25,28], [29], [26], [27,30],
     [31]]) (.leaf [[0], [1,4], [2,8], [5,16], [10], [6,12], [13,28], [14], [17,20],
     [18,25], [19,22,24], [21], [23,29], [26], [27,30], [31]])))))),
  -- 0-4  1-4  2-3
  ([3,6,3,1,0], .split 7 (.leaf [[0], [1], [2,4], [3,5], [6], [7], [9], [11,13], [15], [17],
     [19,21], [23], [25], [27,29], [31]]) (.split 24 (.leaf [[0], [2,4], [6], [8], [10,12],
     [14], [16], [18,20], [22], [24], [25], [26,28], [27,29], [30], [31]]) (.split 3 (.split
     28 (.leaf [[0], [1], [2], [3], [6], [9], [11,12], [14], [17], [19,20], [22], [25],
     [28], [29], [30], [31]]) (.leaf [[0], [1], [2], [3], [6], [9], [11,12], [13,20], [14],
     [15,22], [17], [19,21], [23,30], [25], [27,29], [31]])) (.split 15 (.leaf [[0], [1,8],
     [2,4], [5], [6], [9], [10,12], [11,13], [14], [15], [17], [19,21], [23], [25], [27,29],
     [31]]) (.split 5 (.split 26 (.leaf [[0], [1], [4], [5], [6], [9], [10,13], [14], [17],
     [18,21], [22], [25], [26], [27], [30], [31]]) (.leaf [[0], [1], [4], [5], [6], [9],
     [10,13], [11,18], [14], [17], [19,21], [22], [23,30], [25], [27,29], [31]])) (.split 11
     (.leaf [[0], [1,8], [2,4], [6], [9], [10], [11], [14], [17], [19,20], [22], [25],
     [21,28], [27,29], [23,30], [31]]) (.split 28 (.leaf [[0], [1,8], [2,4], [6], [9,16],
     [10,12], [14], [17], [18,20], [19], [22], [25], [28], [29], [30], [31]]) (.leaf [[0],
     [1,8], [2,4], [6], [9,16], [10,12], [13,20], [14], [17], [18,21], [19,26], [22],
     [23,30], [25], [27,29], [31]])))))))),
  -- 0-1  2-3  4-5
  ([30,15,6,3,0,0], .leaf [[0], [1,2], [3], [4,8], [5,6,11], [7,9,10], [12], [13,14], [15],
     [16,47], [17,18,45,46], [19,44], [20,24,32], [21,22,27,33,34], [23,25,26,37,38,41,42],
     [28,39,43], [29,30,35], [31,36,40], [48], [49,50], [51], [52,56], [53,54,59],
     [55,57,58], [60], [61,62], [63]]),
  -- 0-1  2-4  3-5
  ([29,13,7,3,0,0], .leaf [[0], [1,4], [2,8], [3,6,9], [5], [13], [7,12], [10], [11,14],
     [15], [16,43,44], [17,20,42], [18,24,37], [21,34,41], [19,22,25,47], [23,28,33,36],
     [29,32], [26,46], [27,30,35,38,40], [31,39,45], [48], [49,52], [50,56], [51], [53],
     [54,57,60], [55,61], [58], [59,62], [63]]),
  -- 0-1  2-5  3-4
  ([27,14,7,3,0,0], .leaf [[0], [1,8], [2,4], [3,5], [6], [7,14], [9], [10,13], [11,12],
     [15], [16,34,36], [17,24,43,45], [18,21,39,46], [19,20,38], [22,47], [23,30,41],
     [25,33,40], [27,28,32], [26,29,35,42], [31,37,44], [48], [49,56], [50,52], [51,58],
     [53,60], [54], [55,62], [57], [59,61], [63]]),
  -- 0-2  1-3  4-5
  ([30,15,5,1,1,0], .leaf [[0], [1,2], [3], [4,19], [5,6,17,18], [7], [8,35], [9,10,39],
     [11,33,34], [12,16], [20], [21,22], [23], [24,53,54], [15,25,26,32], [13,14,27,37,38],
     [55], [28,36,48], [29,30,51], [31,52], [40], [41,42], [43], [44,49,50], [45,46,56],
     [47,57,58], [59], [60], [61,62], [63]]),
  -- 0-2  1-4  3-5
  ([29,11,7,1,1,0], .leaf [[0], [1,4], [2,16], [3,6,17], [5], [7,20], [8,33,36], [9,12,37],
     [13,34], [18], [19,22], [15,21], [23], [10,24,32], [11,14,25,35,38], [28,51,54],
     [26,39,53], [27,30,49,52], [29,55], [31,50], [40], [41,44], [42,56], [43,46,48], [45],
     [61], [47,57,60], [58], [59,62], [63]]),
  -- 0-2  1-5  3-4
  ([23,14,7,1,1,0], .leaf [[0], [1,16], [2,4], [3,5], [6], [7,22], [8,35,36], [10,13,32],
     [11,12,34,37], [14,38], [17], [15,18,20], [19,21], [23], [9,24,33], [25,50,53],
     [26,28,49], [27,29,55], [30,39,54], [31,51,52], [40], [41,56], [42,44], [43,45,48],
     [46], [47,58,60], [62], [57], [59,61], [63]]),
  -- 0-3  1-2  4-5
  ([30,15,3,2,1,0], .leaf [[0], [1,2], [3], [4,32], [5,6,35], [7,33,34], [8,17,18],
     [9,10,19], [11,16], [12,20], [13,14,21,22], [15,40], [24], [25,26], [27],
     [28,41,42,49,50], [56], [29,30,57,58], [59], [31,43,51], [36], [37,38], [39], [44,52],
     [45,46,53,54], [47,55], [23,48], [60], [61,62], [63]]),
  -- 0-3  1-4  2-5
  ([27,11,3,3,1,0], .leaf [[0], [1,8], [2,16], [3,10,17], [4,34], [5,12,33], [6,21],
     [7,14,20,32], [9], [11,25], [13,35,40], [18], [19,26], [22,50], [23,24], [27], [28,59],
     [15,29,41], [30,42,49,56], [43,57], [31,51,58], [36], [37,44], [38,52], [39,48], [45],
     [46,61], [47,53,60], [54], [55,62], [63]]),
  -- 0-3  1-5  2-4
  ([23,13,3,3,1,0], .leaf [[0], [1,16], [2,8], [3,18], [4,34], [5,20,32], [6,9], [7,12,33],
     [10], [11,26], [14,35,40], [17], [19,25], [21,51], [15,22,24], [27], [13,28,42],
     [23,29,49], [59], [30,50,57], [31,43,58], [36], [37,52], [38,44], [39,41,48], [45,56],
     [46], [47,62], [53], [54,61], [55,60], [63]]),
  -- 0-4  1-2  3-5
  ([29,7,7,2,1,0], .leaf [[0], [1,4], [2,33], [3,6,32], [5], [7,37], [8,21], [9,12,18],
     [10,16], [13,17,20], [11,14,19,22], [15,23,36], [24], [25,28], [26,56], [27,30,40,48],
     [29], [61], [31,45,49,52], [57,60], [34], [35,38], [39], [42,50], [43,46,53],
     [47,51,54], [41,44,55], [58], [59,62], [63]]),
  -- 0-4  1-3  2-5
  ([27,7,5,3,1,0], .leaf [[0], [1,8], [2,33], [3,10], [4,17], [5,12,16], [6,18,32], [9],
     [11,40], [13,19,24], [7,14,37], [25], [15,27,41], [20], [21,28], [22,36,48],
     [23,30,52], [29], [53,60], [61], [31,45,57], [34], [35,42], [38,49], [39,44,50], [43],
     [46,51,58], [47,59], [26,56], [54], [55,62], [63]]),
  -- 0-4  1-5  2-3
  ([23,7,6,3,1,0], .leaf [[0], [1,16], [2,33], [3,18], [4,9], [5,8], [6,10,32], [7,22,36],
     [11,26,40], [12], [13,28], [14,44], [17], [19,49], [15,20,24], [21,25], [23,37,52],
     [27,41,56], [29], [30,53,57], [45,60], [31,61], [34], [35,48], [38,42], [39,43,50],
     [46], [47,54,58], [62], [51], [55,59], [63]]),
  -- 0-5  1-2  3-4
  ([15,14,7,2,1,0], .leaf [[0], [1,32], [2,5], [3,4], [6], [7,38], [8,18,20], [9,16],
     [10,13,19,21], [11,12,22], [14,17], [15,23,34,36], [24], [25,40,48], [26,28],
     [27,29,56], [30], [31,58,60], [62], [33], [35,37], [39], [41,54], [43,44,51,52],
     [42,45,49], [47,50,53], [46,55], [57], [59,61], [63]]),
  -- 0-5  1-3  2-4
  ([15,13,5,3,1,0], .leaf [[0], [1,32], [2,8], [3,9], [4,16], [5,36], [6,12,17], [7,19,34],
     [10], [11,42], [13,25,40], [14,18,24], [15,26], [20], [21,52], [22,28], [23,38,48],
     [29,44,56], [30], [31,54,60], [62], [33], [35,41], [37,51], [39,45,49], [43], [47,59],
     [46,50,57], [53], [55,61], [27,58], [63]]),
  -- 0-5  1-4  2-3
  ([15,11,6,3,1,0], .leaf [[0], [1,32], [2,16], [3,34], [4,9], [5,8], [6,10,17], [7,21,36],
     [11,25,40], [12], [13,44], [14,20,24], [15,28], [18], [19,50], [22,26], [23,38,52],
     [27,42,56], [30], [31,62], [33], [35,48], [37,41], [39,43,49], [45], [47,61], [51],
     [46,53,57], [54,59], [55,58], [29,60], [63]])
  ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem certificates_ok : certificates.all certified = true := by decide +kernel

/-- The 46 checked local restrictions. Each list gives the visible predecessor
mask of every gate, newest gate first. -/
def forbidden : List (List ℕ) := certificates.map Prod.fst

/-- A set of mutually compatible words for a listed mask has density at most one half. -/
theorem local_bound {ps : List ℕ} (h : ps ∈ forbidden) (S : Finset ℕ)
    (hr : ∀ a ∈ S, a < 2 ^ ps.length)
    (hp : ∀ a ∈ S, ∀ b ∈ S, passes ps a b = true ∨ passes ps b a = true) :
    S.card ≤ 2 ^ (ps.length - 1) := by
  obtain ⟨⟨ms, c⟩, hm, he⟩ := List.mem_map.1 h
  change ms = ps at he
  subst ms
  have hc := List.all_eq_true.1 certificates_ok _ hm
  change check ps (2 ^ (ps.length - 1)) c (List.range (2 ^ ps.length)) = true at hc
  refine check_sound c _ hc S (fun a ha => List.mem_range.2 (hr a ha)) ?_
  intro a ha b hb
  rw [compatible, Bool.or_eq_true]
  exact hp a ha b hb

/-! ### Exhaustion of the ordered triples

Use zero-based indices, oldest first. Pick three different pairs in the
order in which they occur in the list of all possible pairs. Keep precisely
the triples in which every vertex is an endpoint. -/

private def withTail {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: xs => (a, xs) :: withTail xs

private def visibleMasks (k : ℕ) (es : List (ℕ × ℕ)) : List ℕ :=
  ((List.range k).map fun j =>
    es.foldl (fun m e => if e.2 = j then m - 2 ^ (j - 1 - e.1) else m) (2 ^ j - 1)).reverse

/-- Visibility masks on k ordered endpoints with exactly three missing pairs
and no unused gate. The position of a bit in a prefix counts from its right. -/
def tripleMasks (k : ℕ) : List (List ℕ) :=
  let vs := List.range k
  let pairs := vs.flatMap fun j => (List.range j).map fun i => (i, j)
  let triples := (withTail pairs).flatMap fun a =>
    (withTail a.2).flatMap fun b => b.2.map fun c => [a.1, b.1, c]
  (triples.filter fun es => vs.all fun i => es.any fun e => e.1 == i || e.2 == i).map
    (visibleMasks k)

/-- All words are in range and every pair in the given order is strictly
descending and passes the transition test. -/
def legal (ps : List ℕ) : List ℕ → Bool
  | [] => true
  | a :: xs => decide (a < 2 ^ ps.length) &&
    (xs.all fun b => decide (b < a) && passes ps a b) && legal ps xs

private def examples : List (List ℕ × List ℕ) := [
  -- 0-1  0-2  0-3
  ([3,1,0,0], [15,14,13,12,11,3,2,1,0]),
  -- 0-1  0-2  1-3
  ([5,1,0,0], [15,14,13,12,10,3,2,1,0]),
  -- 0-1  0-3  1-2
  ([3,2,0,0], [15,14,13,12,9,3,2,1,0]),
  -- 0-1  1-2  1-3
  ([5,2,0,0], [15,14,13,12,8,3,2,1,0]),
  -- 0-2  0-3  1-2
  ([3,0,1,0], [15,14,11,10,9,5,4,1,0]),
  -- 0-2  1-2  2-3
  ([6,0,1,0], [15,14,11,10,8,5,4,1,0]),
  -- 0-3  1-3  2-3
  ([0,3,1,0], [15,13,11,9,8,6,4,2,0]),
  -- 0-2  0-3  1-4
  ([11,3,1,1,0], [31,30,29,28,27,26,25,24,22,9,7,6,5,4,3,2,1,0]),
  -- 0-2  0-4  1-3
  ([7,5,1,1,0], [31,30,29,28,27,26,25,24,21,10,7,6,5,4,3,2,1,0]),
  -- 0-2  1-3  1-4
  ([11,5,1,1,0], [31,30,29,28,27,26,25,24,20,11,7,6,5,4,3,2,1,0]),
  -- 0-3  0-4  1-2
  ([7,3,2,1,0], [31,30,29,28,27,26,25,24,19,12,7,6,5,4,3,2,1,0]),
  -- 0-3  1-2  1-4
  ([11,3,2,1,0], [31,30,29,28,27,26,25,24,18,13,7,6,5,4,3,2,1,0]),
  -- 0-3  1-2  2-4
  ([13,3,2,1,0], [31,30,29,28,23,22,21,20,18,13,11,10,9,8,3,2,1,0]),
  -- 0-4  1-2  1-3
  ([7,5,2,1,0], [31,30,29,28,27,26,25,24,17,14,7,6,5,4,3,2,1,0]),
  -- 0-4  1-2  2-3
  ([7,6,2,1,0], [31,30,29,28,23,22,21,20,17,14,11,10,9,8,3,2,1,0]),
  -- 0-4  1-3  2-3
  ([7,4,3,1,0], [31,30,27,26,23,22,19,18,17,14,13,12,9,8,5,4,1,0])
  ]

private def aboveHalf (ps : List ℕ) (xs : List ℕ) : Bool :=
  decide (2 ^ (ps.length - 1) < xs.length) && legal ps xs

private def classified (ps : List ℕ) : Bool :=
  forbidden.contains ps || examples.any fun e => e.1 == ps && aboveHalf ps e.2

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem triple_counts :
    ([3, 4, 5, 6].map fun k =>
      ((tripleMasks k).length, ((tripleMasks k).filter fun ps => forbidden.contains ps).length)) =
    [(1, 1), (16, 9), (30, 21), (15, 15)] := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem classified_all :
    ([3, 4, 5, 6].flatMap tripleMasks).all classified = true := by decide +kernel

/-- Every enumerated mask has either the verified upper bound or an explicit
legal sequence longer than half the cube. -/
theorem triple_cases {k : ℕ} (hk : k ∈ [3, 4, 5, 6]) {ps : List ℕ}
    (hm : ps ∈ tripleMasks k) :
    ps ∈ forbidden ∨ ∃ xs, 2 ^ (ps.length - 1) < xs.length ∧ legal ps xs = true := by
  have hc := List.all_eq_true.1 classified_all ps (List.mem_flatMap.2 ⟨k, hk, hm⟩)
  simp only [classified, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true,
    Bool.and_eq_true, beq_iff_eq, aboveHalf, decide_eq_true_eq] at hc
  rcases hc with h | ⟨⟨ms, xs⟩, _, he, hl⟩
  · exact Or.inl h
  · change ms = ps at he
    subst ms
    exact Or.inr ⟨xs, hl⟩

/-- Missing pairs 03, 15, 24. A trace of exactly half the cube is legal
even with a visible edge between each two consecutive gates. -/
theorem six_gate_example :
    [23, 13, 3, 3, 1, 0] ∈ forbidden ∧
    ∃ xs, xs.length = 32 ∧ legal [23, 13, 3, 3, 1, 0] xs = true := by
  refine ⟨by decide +kernel,
    [63,62,61,60,59,58,57,56,53,46,39,38,37,36,27,26,
     23,22,21,19,18,17,14,13,12,10,9,8,5,4,1,0], rfl, ?_⟩
  decide +kernel

/-- Partition the NOT outputs into a block of interest and the remaining bits.
For two comparable inputs agreeing outside the block, every rise in the block
must have a visible earlier drop. No adjacency of the selected gates is required. -/
structure Restriction (zs : List ((X → Bool) → Bool)) (ps : List ℕ) where
  block : List ((X → Bool) → Bool)
  rest : List ((X → Bool) → Bool)
  size : block.length = ps.length
  total : block.length + rest.length = zs.length
  covers : ∀ z ∈ zs, z ∈ block ∨ z ∈ rest
  step : ∀ x y, Le x y → notVal rest x = notVal rest y →
    passes ps (notVal block x) (notVal block y) = true

private theorem count_fibres {Y : Type} (S : Finset Y) (f : Y → ℕ) (n b : ℕ)
    (range_f : ∀ x ∈ S, f x < n) (bound : ∀ i, (S.filter fun x => f x = i).card ≤ b) :
    S.card ≤ n * b := by
  classical
  have h : ∀ i, (S.filter fun x => f x < i).card ≤ i * b := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have hsub : (S.filter fun x => f x < i + 1) ⊆
          (S.filter fun x => f x < i) ∪ (S.filter fun x => f x = i) := by
        intro x hx
        obtain ⟨hxs, hxi⟩ := mem_filter.1 hx
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hxi) with hl | he
        · exact mem_union.2 (Or.inl (mem_filter.2 ⟨hxs, hl⟩))
        · exact mem_union.2 (Or.inr (mem_filter.2 ⟨hxs, he⟩))
      rw [Nat.succ_mul]
      exact le_trans (card_le_card hsub)
        (le_trans (card_union_le _ _) (Nat.add_le_add ih (bound i)))
  have he : (S.filter fun x => f x < n) = S := by
    ext x
    exact ⟨fun h => (mem_filter.1 h).1, fun h => mem_filter.2 ⟨h, range_f x h⟩⟩
  have h' := h n
  rwa [he] at h'

/-- Lift the local bound by fixing all the other NOT outputs. -/
theorem Restriction.bound {zs : List ((X → Bool) → Bool)} {ps : List ℕ}
    (d : Restriction zs ps) (bad : ps ∈ forbidden) (S : Finset (X → Bool)) (tr : Trace zs S) :
    S.card ≤ 2 ^ (zs.length - 1) := by
  classical
  have hpos : 0 < ps.length := by
    cases ps with
    | nil => exact False.elim ((by decide +kernel : [] ∉ forbidden) bad)
    | cons => simp
  have hn : zs.length - 1 = d.rest.length + (ps.length - 1) := by
    have := d.size
    have := d.total
    omega
  rw [hn, pow_add]
  refine count_fibres S (notVal d.rest) _ _ (fun x _ => notVal_lt _ x) ?_
  intro i
  let T := S.filter fun x => notVal d.rest x = i
  have hm : ∀ x ∈ T, x ∈ S ∧ notVal d.rest x = i := fun _ hx => mem_filter.1 hx
  have hi : Set.InjOn (notVal d.block) (T : Set (X → Bool)) := by
    intro x hx y hy he
    have hr := (hm x hx).2.trans (hm y hy).2.symm
    apply tr.2 x (hm x hx).1 y (hm y hy).1
    apply eq_notVal_of_agree
    intro z hz
    rcases d.covers z hz with hb | ho
    · exact agree_of_value _ _ _ he z hb
    · exact agree_of_value _ _ _ hr z ho
  change T.card ≤ _
  rw [← card_image_of_injOn hi]
  apply local_bound bad
  · intro a ha
    obtain ⟨x, _, rfl⟩ := mem_image.1 ha
    rw [← d.size]
    exact notVal_lt _ _
  · intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
    have hr := (hm x hx).2.trans (hm y hy).2.symm
    rcases tr.1 x (hm x hx).1 y (hm y hy).1 with hxy | hyx
    · exact Or.inl (d.step x y hxy hr)
    · exact Or.inr (d.step y x hyx hr.symm)

end NotTrace

/-- A lower bound from any upper bound on the number of NOT states along chains. -/
theorem fisch_trace_sharp {p : ℕ} [Fact p.Prime] (t L m : ℕ)
    (ht : 2 ≤ t) (hL : 2 ≤ L) (htL : t ≤ 2 ^ L)
    (hp1 : 64 * t ^ 2 * L < p) (hp2 : p ≤ 128 * t ^ 2 * L)
    (hpm : p ^ 2 ≤ 2 ^ (m - 1) + 1)
    {l zs : List ((FischIn p m → Bool) → Bool)}
    (h : NSeqZ l zs) (hF : fischFn p t m ∈ l)
    (bound : ∀ S, NotTrace.Trace zs S → S.card ≤ 2 ^ (m - 2)) :
    8 ^ t ≤ 2 * l.length := by
  have hm := three_le_of_sq_le hpm
  have hr : m - 1 = m - 2 + 1 := by omega
  apply fisch_of_high t L m ht hL htL hp1 hp2 hpm h hF
  intro x hx
  rw [hr] at hx
  refine NotTrace.high h hF ?_ bound hx
  rw [← hr]
  exact kardesFn_low _ (fun x : FischIn p m → Bool => polyFn p t fun e => x (.inl e))

/-- Each of the 46 certified local patterns suffices, even if the remaining
NOTs use every earlier output. The step hypothesis concerns the actual trace. -/
theorem fisch_forbidden_sharp {p : ℕ} [Fact p.Prime] (t L m : ℕ)
    (ht : 2 ≤ t) (hL : 2 ≤ L) (htL : t ≤ 2 ^ L)
    (hp1 : 64 * t ^ 2 * L < p) (hp2 : p ≤ 128 * t ^ 2 * L)
    (hpm : p ^ 2 ≤ 2 ^ (m - 1) + 1)
    {l zs : List ((FischIn p m → Bool) → Bool)}
    (h : NSeqZ l zs) (hF : fischFn p t m ∈ l)
    (hn : zs.length = m - 1) {ps : List ℕ}
    (d : NotTrace.Restriction zs ps) (bad : ps ∈ NotTrace.forbidden) :
    8 ^ t ≤ 2 * l.length := by
  apply fisch_trace_sharp t L m ht hL htL hp1 hp2 hpm h hF
  intro S tr
  have he : zs.length - 1 = m - 2 := by omega
  rw [← he]
  exact d.bound bad S tr

/-! ## Reading the NOT vector with monotone gates

Keep all NOT connections. For any integer threshold j, append an output
bit as a tie breaker when comparing the NOT vector with j. Freezing the
NOTs to the bits of j and then folding their input wires backwards costs
one extra binary gate per NOT. The threshold need not occur on any input.
-/

namespace NotTrace

variable {X : Type} [DecidableEq X]

/-- Accept below the threshold and use F at equality. -/
def cut (zs : List ((X → Bool) → Bool)) (j : ℕ) (F : (X → Bool) → Bool)
    (x : X → Bool) : Bool :=
  decide (notVal zs x < j ∨ (notVal zs x = j ∧ F x = true))

/-- The suffix can supply any tie breaker already in the extended program. -/
private def CanCut (zs : List ((X → Bool) → Bool)) (j : ℕ)
    (L : List ((X → Bool) → Bool)) : Prop :=
  ∀ W, MonoSeq W → (∀ f ∈ L, f ∈ W) → ∀ u ∈ W, HasMonoCircuit (cut zs j u) (W.length + zs.length)

private theorem CanCut.cons {zs L : List ((X → Bool) → Bool)} {j : ℕ}
    (h : CanCut zs j L) (v : (X → Bool) → Bool) : CanCut zs j (v :: L) :=
  fun W hw hs => h W hw (fun f hf => hs f (List.mem_cons_of_mem _ hf))

private theorem cut_step (zs : List ((X → Bool) → Bool)) (j : ℕ)
    (f f' u : (X → Bool) → Bool) (hf : ∀ x, notVal zs x = j / 2 → f x = f' x) :
    cut ((fun x => !f x) :: zs) j u =
      cut zs (j / 2) (fun x => if j % 2 = 0 then f' x && u x else f' x || u x) := by
  funext x
  apply Bool.eq_iff_iff.2
  simp only [cut, decide_eq_true_eq]
  rw [notVal]
  by_cases he : notVal zs x = j / 2
  · rw [hf x he]
    split <;> cases f' x <;> cases u x <;> simp <;> omega
  · have := Bool.toNat_le (!f x)
    omega

private theorem cut_program {l zs : List ((X → Bool) → Bool)} (h : NSeqZ l zs)
    (j : ℕ) (hj : j < 2 ^ zs.length) :
    ∃ L, MonoSeq L ∧ L.length = l.length ∧ CanCut zs j L ∧
      ∀ f ∈ l, ∃ f' ∈ L, ∀ x, notVal zs x = j → f x = f' x := by
  induction h generalizing j with
  | nil =>
    have hj0 : j = 0 := by simpa using hj
    subst j
    refine ⟨[], .nil, rfl, ?_, fun _ hf => by cases hf⟩
    intro W hw _ u hu
    have he : cut [] 0 u = u := by
      funext x
      simp [cut, notVal]
    rw [he]
    exact ⟨W, hw, hu, by simp⟩
  | @var l zs i _ ih =>
    obtain ⟨L, hl, hn, hc, hm⟩ := ih j hj
    refine ⟨(fun x => x i) :: L, hl.var i, by simp [hn], hc.cons _, fun f hf => ?_⟩
    rcases List.mem_cons.1 hf with rfl | hf
    · exact ⟨_, List.mem_cons_self, fun _ _ => rfl⟩
    · obtain ⟨f', hf', he⟩ := hm f hf
      exact ⟨f', List.mem_cons_of_mem _ hf', he⟩
  | @const l zs b _ ih =>
    obtain ⟨L, hl, hn, hc, hm⟩ := ih j hj
    refine ⟨(fun _ => b) :: L, hl.const b, by simp [hn], hc.cons _, fun f hf => ?_⟩
    rcases List.mem_cons.1 hf with rfl | hf
    · exact ⟨_, List.mem_cons_self, fun _ _ => rfl⟩
    · obtain ⟨f', hf', he⟩ := hm f hf
      exact ⟨f', List.mem_cons_of_mem _ hf', he⟩
  | @and l zs f g _ hf hg ih =>
    obtain ⟨L, hl, hn, hc, hm⟩ := ih j hj
    obtain ⟨f', hf', he⟩ := hm f hf
    obtain ⟨g', hg', he'⟩ := hm g hg
    refine ⟨(fun x => f' x && g' x) :: L, hl.and hf' hg', by simp [hn], hc.cons _,
      fun v hv => ?_⟩
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨_, List.mem_cons_self, fun x hx => by simp only [he x hx, he' x hx]⟩
    · obtain ⟨v', hv', hvv⟩ := hm v hv
      exact ⟨v', List.mem_cons_of_mem _ hv', hvv⟩
  | @or l zs f g _ hf hg ih =>
    obtain ⟨L, hl, hn, hc, hm⟩ := ih j hj
    obtain ⟨f', hf', he⟩ := hm f hf
    obtain ⟨g', hg', he'⟩ := hm g hg
    refine ⟨(fun x => f' x || g' x) :: L, hl.or hf' hg', by simp [hn], hc.cons _,
      fun v hv => ?_⟩
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨_, List.mem_cons_self, fun x hx => by simp only [he x hx, he' x hx]⟩
    · obtain ⟨v', hv', hvv⟩ := hm v hv
      exact ⟨v', List.mem_cons_of_mem _ hv', hvv⟩
  | @neg l zs f _ hf ih =>
    rw [List.length_cons, pow_succ] at hj
    obtain ⟨L, hl, hn, hc, hm⟩ := ih (j / 2) (by omega)
    obtain ⟨f', hf', he⟩ := hm f hf
    let b := decide (j % 2 = 1)
    refine ⟨(fun _ => b) :: L, hl.const b, by simp [hn], ?_, fun v hv => ?_⟩
    · intro W hw hs u hu
      have hfW := hs f' (List.mem_cons_of_mem _ hf')
      rw [cut_step zs j f f' u he, List.length_cons]
      by_cases hj0 : j % 2 = 0
      · simp only [ite_eq_left hj0]
        have hW := hw.and hfW hu
        have hres := hc _ hW (fun a ha => List.mem_cons_of_mem _ (hs a
          (List.mem_cons_of_mem _ ha))) _ List.mem_cons_self
        rw [List.length_cons, Nat.add_right_comm] at hres
        exact hres
      · simp only [ite_eq_right hj0]
        have hW := hw.or hfW hu
        have hres := hc _ hW (fun a ha => List.mem_cons_of_mem _ (hs a
          (List.mem_cons_of_mem _ ha))) _ List.mem_cons_self
        rw [List.length_cons, Nat.add_right_comm] at hres
        exact hres
    · rcases List.mem_cons.1 hv with rfl | hv
      · refine ⟨_, List.mem_cons_self, fun x hx => ?_⟩
        rw [notVal] at hx
        cases hfx : f x <;> simp [hfx, b] at hx ⊢ <;> omega
      · obtain ⟨v', hv', hvv⟩ := hm v hv
        refine ⟨v', List.mem_cons_of_mem _ hv', fun x hx => hvv x ?_⟩
        rw [notVal] at hx
        have := Bool.toNat_le (!f x)
        omega

end NotTrace

/-- A monotone comparison with at most one extra entry per NOT. -/
theorem NSeqZ.cut_mono {l zs : List ((X → Bool) → Bool)} (h : NSeqZ l zs)
    {F : (X → Bool) → Bool} (hF : F ∈ l) {j : ℕ} (hj : j < 2 ^ zs.length) :
    HasMonoCircuit (NotTrace.cut zs j F) (l.length + zs.length) := by
  obtain ⟨L, hl, hn, hc, hm⟩ := NotTrace.cut_program h j hj
  obtain ⟨G, hg, he⟩ := hm F hF
  have heq : NotTrace.cut zs j F = NotTrace.cut zs j G := by
    funext x
    by_cases hz : notVal zs x = j
    · simp [NotTrace.cut, he x hz]
    · simp [NotTrace.cut, hz]
  rw [heq, ← hn]
  exact hc L hl (fun _ hmem => hmem) G hg

namespace NotTrace

/-- Exceptional coefficient vectors in the positive tests. -/
def graphError (p t s : ℕ) : ℕ := s * (2 * (t - 1)) ^ t + (t - 1) * p ^ (t - 1)

/-- Exceptional dense test labellings, before conditioning on rejection. -/
def denseError (p t M s : ℕ) : ℕ := s * ((t - 1) ^ t * M ^ (p ^ 2 - t))

variable {p : ℕ} [Fact p.Prime]

/-- Count form of the approximation dichotomy. A monotone test accepting
more than the positive allowance rejects very few dense tests. -/
theorem dense_of_graphs {t M s : ℕ} (ht : 2 ≤ t) (hM : 1 ≤ M)
    {G : (Ent p → Bool) → Bool} (hc : HasMonoCircuit G s)
    (hpos : graphError p t s < (univ.filter fun c : Fin t → ZMod p => G (graphT c) = true).card) :
    (univ.filter fun ψ : Ent p → Fin M => G (negT ψ) = false).card ≤ denseError p t M s := by
  classical
  have hr : 1 ≤ t - 1 := by omega
  have he : t - 1 + 1 = t := by omega
  have hd := approx_dichotomy (X := Ent p) (P := Fin t → ZMod p) (Q := Ent p → Fin M)
    (t - 1) 1 (M ^ (p ^ 2 - t)) hr graphT negT
    (fun S hS => by
      have h' := pos_monomial_poly (p := p) (s := t) S (by omega)
      convert h' using 3)
    (fun S hS => by
      have h' := neg_clause_poly (p := p) (M := M) S
      have hle : M ^ (p ^ 2 - S.card) ≤ M ^ (p ^ 2 - t) := Nat.pow_le_pow_right hM (by omega)
      convert h'.trans hle using 3)
    hc
  rw [he] at hd
  rcases hd with hd | ⟨C, hw, hC⟩
  · exact hd
  · have hcl := pos_clause_poly (p := p) (s := t) (by omega) C
    rw [← two_mul, mul_one] at hC
    exact False.elim (hpos.not_ge (hC.trans (Nat.add_le_add_left
      (hcl.trans (Nat.mul_le_mul_right _ hw)) _)))

private theorem quantile {A : Type} [Fintype A] (v : A → ℕ) (n e : ℕ)
    (hv : ∀ a, v a ≤ n) (he : e < Fintype.card A) :
    ∃ j ≤ n, (univ.filter fun a => v a < j).card ≤ e ∧
      e < (univ.filter fun a => v a ≤ j).card := by
  classical
  let P := fun j => e < (univ.filter fun a => v a ≤ j).card
  have hn : P n := by
    have hu : (univ.filter fun a => v a ≤ n) = univ := by ext a; simp [hv a]
    unfold P
    rwa [hu, card_univ]
  have hex : ∃ j, P j := ⟨n, hn⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hn, ?_, Nat.find_spec hex⟩
  by_cases hz : Nat.find hex = 0
  · simp [hz]
  · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    have hset : (univ.filter fun a => v a < Nat.find hex) =
        (univ.filter fun a => v a ≤ Nat.find hex - 1) := by
      ext a
      simp only [mem_filter, mem_univ, true_and]
      omega
    rw [hset]
    exact Nat.le_of_not_gt hmin

end NotTrace

section CutDistributions

open NotTrace

variable {p : ℕ} [Fact p.Prime]

/-- One threshold separates most polynomial graphs from most rejected dense
tests in the reverse direction. The same threshold works for every M.
The substitution may fix any context, including other rejected blocks. -/
theorem NSeqZ.poly_cut {l zs : List ((X → Bool) → Bool)} (h : NSeqZ l zs)
    {F : (X → Bool) → Bool} (hF : F ∈ l) (σ : Subst X (Ent p)) {t : ℕ}
    (ht : 2 ≤ t) (hσ : ∀ Y, F (σ.apply Y) = polyFn p t Y)
    (he : graphError p t (l.length + zs.length) < p ^ t) :
    ∃ j ≤ notVal zs (σ.apply (fun _ => false)),
      (univ.filter fun c : Fin t → ZMod p => notVal zs (σ.apply (graphT c)) < j).card ≤
        graphError p t (l.length + zs.length) ∧
      ∀ M : ℕ, 1 ≤ M →
        (univ.filter fun ψ : Ent p → Fin M =>
          polyFn p t (negT ψ) = false ∧ j ≤ notVal zs (σ.apply (negT ψ))).card ≤
          denseError p t M (l.length + zs.length) := by
  classical
  let v := fun c : Fin t → ZMod p => notVal zs (σ.apply (graphT c))
  let n := notVal zs (σ.apply (fun _ => false))
  have hv : ∀ c, v c ≤ n := by
    intro c
    apply h.lex.1
    intro i hi
    cases hiσ : σ i <;> simp [Subst.apply, hiσ] at hi ⊢
    exact hi
  have he' : graphError p t (l.length + zs.length) < Fintype.card (Fin t → ZMod p) := by
    rwa [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  obtain ⟨j, hj, hsmall, hlarge⟩ := quantile v n _ hv he'
  refine ⟨j, hj, hsmall, fun M hM => ?_⟩
  have hc := (h.cut_mono hF (lt_of_le_of_lt hj (notVal_lt _ _))).subst σ
  have hp : graphError p t (l.length + zs.length) <
      (univ.filter fun c : Fin t → ZMod p => cut zs j F (σ.apply (graphT c)) = true).card := by
    apply lt_of_lt_of_le hlarge
    apply card_le_card
    intro c hc'
    have hle := (mem_filter.1 hc').2
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    simp only [cut, decide_eq_true_eq, hσ, polyFn_graphT, and_true]
    exact lt_or_eq_of_le hle
  apply le_trans _ (dense_of_graphs ht hM hc hp)
  apply card_le_card
  intro ψ hψ
  obtain ⟨hneg, hle⟩ := (mem_filter.1 hψ).2
  exact mem_filter.2 ⟨mem_univ _, by simp [Function.comp, cut, hσ, hneg, Nat.not_lt.2 hle]⟩

/-- Padding identifies a copy of POLY on which parity leaves only values
0 through 2^(m-2), inclusive, for the NOT number. -/
theorem fisch_pad_range {t m : ℕ} (hpm : p ^ 2 ≤ 2 ^ (m - 1) + 1)
    {l zs : List ((FischIn p m → Bool) → Bool)} (h : NSeqZ l zs)
    (hF : fischFn p t m ∈ l) (hn : zs.length = m - 1) (Y : Ent p → Bool) :
    fischFn p t m ((padSubst p m).apply Y) = polyFn p t Y ∧
      notVal zs ((padSubst p m).apply Y) ≤ 2 ^ (m - 2) := by
  have hm := three_le_of_sq_le hpm
  have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ', show m - 1 + 1 = m by omega]
  have h3 : 2 ^ 2 ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hw : 2 ^ (m - 1) - 3 < weight ((padSubst p m).apply Y) := by
    have := weight_padSubst m Y
    omega
  let H := fun x : FischIn p m → Bool => polyFn p t fun e => x (.inl e)
  constructor
  · exact (kardesFn_high _ H _ hw).trans (congrFun (polyFn_padSubst (p := p) t m) Y)
  · have hb := h.parity_potential hF _ (kardesFn_low _ H) ((padSubst p m).apply Y)
    rw [hn] at hb
    have hr : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
      rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
    omega

/-- Distributional constraint at the last negation, with no hypothesis
on dependencies or trace length. Counts are over coefficients and labellings. -/
theorem fisch_distribution_cut {t m : ℕ} (ht : 2 ≤ t) (hpm : p ^ 2 ≤ 2 ^ (m - 1) + 1)
    {l zs : List ((FischIn p m → Bool) → Bool)} (h : NSeqZ l zs)
    (hF : fischFn p t m ∈ l) (hn : zs.length = m - 1)
    (he : graphError p t (l.length + zs.length) < p ^ t) :
    ∃ j ≤ 2 ^ (m - 2),
      (univ.filter fun c : Fin t → ZMod p =>
        notVal zs ((padSubst p m).apply (graphT c)) < j).card ≤
        graphError p t (l.length + zs.length) ∧
      ∀ M : ℕ, 1 ≤ M →
        (univ.filter fun ψ : Ent p → Fin M =>
          polyFn p t (negT ψ) = false ∧
          j ≤ notVal zs ((padSubst p m).apply (negT ψ))).card ≤
          denseError p t M (l.length + zs.length) := by
  have hpad := fisch_pad_range hpm h hF hn
  obtain ⟨j, hj, hrest⟩ := h.poly_cut hF (padSubst p m) ht (fun Y => (hpad Y).1) he
  exact ⟨j, hj.trans (hpad _).2, hrest⟩

end CutDistributions
/-! ## Forcing changes while the answer remains false -/

namespace NotTrace

variable {X Y I : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq I]

/-- A chain starting at x with k strict decreases of the NOT number.
The output is false at every vertex, including the last one. -/
inductive RejectPath (zs : List ((X → Bool) → Bool)) (F : (X → Bool) → Bool) :
    (X → Bool) → ℕ → Prop
  | stop {x} (hx : F x = false) : RejectPath zs F x 0
  | step {x y k} (hx : F x = false) (hle : Le x y) (hd : notVal zs y < notVal zs x)
      (tail : RejectPath zs F y k) : RejectPath zs F x (k + 1)

theorem RejectPath.budget {zs : List ((X → Bool) → Bool)} {F : (X → Bool) → Bool}
    {x : X → Bool} {k : ℕ} (h : RejectPath zs F x k) : k ≤ notVal zs x := by
  induction h with
  | stop => exact Nat.zero_le _
  | step _ _ hd _ ih => omega

private theorem subst_le (σ : Subst X Y) {a b : Y → Bool} (hle : Le a b) :
    Le (σ.apply a) (σ.apply b) := by
  intro i hi
  cases h : σ i with
  | inl v =>
    simp only [Subst.apply, h] at hi ⊢
    exact hle v hi
  | inr c =>
    simp only [Subst.apply, h] at hi ⊢
    exact hi

/-- A monotone-hard projection above its zero input forces a rejected
point whose NOT number is strictly smaller. -/
theorem reject_step {l zs : List ((X → Bool) → Bool)} (h : NSeqZ l zs)
    {F : (X → Bool) → Bool} (hF : F ∈ l) (σ : Subst X Y)
    {H : (Y → Bool) → Bool} (hσ : ∀ y, F (σ.apply y) = H y)
    (hard : ¬ HasMonoCircuit H (l.length + zs.length)) :
    ∃ y, H y = false ∧ notVal zs (σ.apply y) < notVal zs (σ.apply (fun _ => false)) := by
  let j := notVal zs (σ.apply (fun _ => false))
  by_contra hn
  apply hard
  have hc := (h.cut_mono hF (notVal_lt zs (σ.apply (fun _ => false)))).subst σ
  have he : cut zs j F ∘ σ.apply = H := by
    funext y
    have hle : notVal zs (σ.apply y) ≤ j :=
      h.lex.1 _ _ (subst_le σ (fun _ hbad => by cases hbad))
    apply Bool.eq_iff_iff.2
    simp only [Function.comp, cut, decide_eq_true_eq, hσ]
    constructor
    · rintro (hlt | ⟨_, hy⟩)
      · cases hy : H y
        · exact False.elim (hn ⟨y, hy, hlt⟩)
        · rfl
      · exact hy
    · intro hy
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, hy⟩
  rw [← he]
  exact hc

/-- A monotone projection onto a disjunction of independent copies. -/
def Packs (F : (X → Bool) → Bool) (σ : Subst X (I × Y)) (H : (Y → Bool) → Bool) : Prop :=
  ∀ a, F (σ.apply a) = true ↔ ∃ i : I, H (fun y => a (i, y)) = true

private def fill (a : I × Y → Bool) (i : I) (b : Y → Bool) (v : I × Y) : Bool :=
  if v.1 = i then b v.2 else a v

private def slot (σ : Subst X (I × Y)) (a : I × Y → Bool) (i : I) : Subst X Y :=
  fun x => match σ x with
    | .inl v => if v.1 = i then .inl v.2 else .inr (a v)
    | .inr c => .inr c

private theorem slot_apply (σ : Subst X (I × Y)) (a : I × Y → Bool) (i : I) (b : Y → Bool) :
    (slot σ a i).apply b = σ.apply (fill a i b) := by
  funext x
  cases hx : σ x with
  | inl v =>
    by_cases hv : v.1 = i <;> simp [Subst.apply, slot, fill, hx, hv]
  | inr c => simp [Subst.apply, slot, hx]

private theorem slot_value {F : (X → Bool) → Bool} {σ : Subst X (I × Y)}
    {H : (Y → Bool) → Bool} (hp : Packs F σ H)
    (a : I × Y → Bool) (ha : ∀ i, H (fun y => a (i, y)) = false) (i : I) (b : Y → Bool) :
    F ((slot σ a i).apply b) = H b := by
  rw [slot_apply]
  apply Bool.eq_iff_iff.2
  rw [hp]
  constructor
  · rintro ⟨j, hj⟩
    by_cases he : j = i
    · subst j
      simpa [fill] using hj
    · simp [fill, he, ha j] at hj
  · exact fun hb => ⟨i, by simpa [fill] using hb⟩

private theorem from_context {l zs : List ((X → Bool) → Bool)} (h : NSeqZ l zs)
    {F : (X → Bool) → Bool} (hF : F ∈ l) {σ : Subst X (I × Y)} {H : (Y → Bool) → Bool}
    (hp : Packs F σ H) (hard : ¬ HasMonoCircuit H (l.length + zs.length)) (S : Finset I)
    (a : I × Y → Bool) (ha : ∀ i, H (fun y => a (i, y)) = false)
    (fresh : ∀ i ∈ S, ∀ y, a (i, y) = false) :
    RejectPath zs F (σ.apply a) S.card := by
  induction S using Finset.induction_on generalizing a with
  | empty =>
    apply RejectPath.stop
    cases he : F (σ.apply a)
    · rfl
    · obtain ⟨i, hi⟩ := (hp a).1 he
      simp [ha i] at hi
  | @insert i S hi ih =>
    obtain ⟨b, hb, hd⟩ := reject_step h hF (slot σ a i) (slot_value hp a ha i) hard
    have hz : fill a i (fun _ => false) = a := by
      funext v
      obtain ⟨j, y⟩ := v
      by_cases hj : j = i
      · subst j
        simp [fill, fresh i (mem_insert_self _ _) y]
      · simp [fill, hj]
    have hle : Le a (fill a i b) := by
      intro v hv
      obtain ⟨j, y⟩ := v
      by_cases hj : j = i
      · subst j
        rw [fresh i (mem_insert_self _ _) y] at hv
        cases hv
      · simpa [fill, hj] using hv
    have hr : F (σ.apply a) = false := by
      cases he : F (σ.apply a)
      · rfl
      · obtain ⟨j, hj⟩ := (hp a).1 he
        simp [ha j] at hj
    rw [slot_apply, slot_apply, hz] at hd
    rw [card_insert_of_notMem hi]
    refine .step hr (subst_le σ hle) hd (ih (fill a i b) ?_ ?_)
    · intro j
      by_cases hj : j = i
      · subst j
        simpa [fill] using hb
      · simpa [fill, hj] using ha j
    · intro j hj y
      have hne : j ≠ i := fun he => hi (he ▸ hj)
      simpa [fill, hne] using fresh j (mem_insert_of_mem hj) y

/-- With no restrictions on wiring, each independent copy costs one
strict change on a single chain of rejected inputs. -/
theorem Packs.path [Fintype I] {l zs : List ((X → Bool) → Bool)} {F : (X → Bool) → Bool}
    {σ : Subst X (I × Y)} {H : (Y → Bool) → Bool} (hp : Packs F σ H)
    (h : NSeqZ l zs) (hF : F ∈ l) (h0 : H (fun _ => false) = false)
    (hard : ¬ HasMonoCircuit H (l.length + zs.length)) :
    RejectPath zs F (σ.apply (fun _ => false)) (Fintype.card I) :=
  from_context h hF hp hard univ _ (fun _ => h0) (fun _ _ _ => rfl)

end NotTrace

section PackedPoly

open NotTrace

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

/-- Lift a projection on the matrix to the padded input. -/
def padLift {Y : Type} (m : ℕ) (σ : Subst (Ent p) Y) : Subst (FischIn p m) Y
  | .inl e => σ e
  | .inr _ => .inr true

theorem padLift_apply {Y : Type} (m : ℕ) (σ : Subst (Ent p) Y) (a : Y → Bool) :
    (padLift m σ).apply a = (padSubst p m).apply (σ.apply a) := by
  funext x
  cases x <;> rfl

/-- A size bound or a single chain with K strict decreases, even for
complete NOT dependency graphs. Packing is an explicit hypothesis. -/
theorem fisch_packed_path {t m K u L : ℕ} (hpm : p ^ 2 ≤ 2 ^ (m - 1) + 1)
    (hu : 2 ≤ u) (hL : 2 ≤ L) (huL : u ≤ 2 ^ L)
    (hq1 : 64 * u ^ 2 * L < q) (hq2 : q ≤ 128 * u ^ 2 * L)
    {l zs : List ((FischIn p m → Bool) → Bool)} (h : NSeqZ l zs)
    (hF : fischFn p t m ∈ l) (hn : zs.length = m - 1)
    {σ : Subst (Ent p) (Fin K × Ent q)} (pack : Packs (polyFn p t) σ (polyFn q u)) :
    8 ^ u ≤ 2 * (l.length + zs.length) ∨
      (RejectPath zs (fischFn p t m) ((padLift m σ).apply (fun _ => false)) K ∧
        K ≤ 2 ^ (m - 2)) := by
  by_cases hc : HasMonoCircuit (polyFn q u) (l.length + zs.length)
  · exact Or.inl (poly_exp_sharp u L _ hu hL huL hq1 hq2 hc)
  have hpad := fisch_pad_range hpm h hF hn
  have hp : Packs (fischFn p t m) (padLift m σ) (polyFn q u) := by
    intro a
    rw [padLift_apply, (hpad _).1]
    exact pack a
  have hpath := hp.path h hF (polyFn_false u) hc
  rw [Fintype.card_fin] at hpath
  refine Or.inr ⟨hpath, ?_⟩
  apply hpath.budget.trans
  rw [padLift_apply]
  exact (hpad _).2

end PackedPoly
section QuantitativeCuts

open NotTrace

variable {p : ℕ} [Fact p.Prime]

/-- The positive allowance is small throughout the sharp prime range. -/
theorem graphError_small {t L s : ℕ} (ht : 2 ≤ t) (hL : 2 ≤ L)
    (hp1 : 64 * t ^ 2 * L < p) (hs : s ≤ 4 ^ t) :
    4 * graphError p t s < p ^ t := by
  have ht2 : t ≤ t ^ 2 := Nat.le_self_pow (by norm_num) t
  have hscale : 64 * t ^ 2 ≤ 64 * t ^ 2 * L := Nat.le_mul_of_pos_right _ (by omega)
  have hp : 64 * t < p := by omega
  have ha : 8 * (s * (2 * (t - 1)) ^ t) < p ^ t := by
    calc 8 * (s * (2 * (t - 1)) ^ t)
        ≤ 8 ^ t * (4 ^ t * (2 * (t - 1)) ^ t) :=
          Nat.mul_le_mul (Nat.le_self_pow (by omega) 8) (Nat.mul_le_mul_right _ hs)
      _ = (8 * (4 * (2 * (t - 1)))) ^ t := by rw [← mul_pow, ← mul_pow]
      _ < p ^ t := Nat.pow_lt_pow_left (by omega) (by omega)
  have hb : 8 * ((t - 1) * p ^ (t - 1)) ≤ p ^ t := by
    calc 8 * ((t - 1) * p ^ (t - 1)) = (8 * (t - 1)) * p ^ (t - 1) := by ring
      _ ≤ p * p ^ (t - 1) := Nat.mul_le_mul_right _ (by omega)
      _ = p ^ t := by rw [← pow_succ', show t - 1 + 1 = t by omega]
  unfold graphError
  omega

/-- At M = 8t, dense test errors and accidental polynomial witnesses
together occupy at most a 2^(1-t) fraction of all labellings. -/
theorem denseError_scale {t L s : ℕ} (ht : 2 ≤ t) (hL : 2 ≤ L) (htL : t ≤ 2 ^ L)
    (hp1 : 64 * t ^ 2 * L < p) (hp2 : p ≤ 128 * t ^ 2 * L) (hs : s ≤ 4 ^ t) :
    2 ^ t * (denseError p t (8 * t) s + p ^ t * ((8 * t - 1) ^ p * (8 * t) ^ (p ^ 2 - p))) ≤
      2 * (8 * t) ^ (p ^ 2) := by
  have htt : t ≤ t ^ 2 := Nat.le_self_pow (by norm_num) t
  have hscale : 64 * t ^ 2 ≤ 64 * t ^ 2 * L := Nat.le_mul_of_pos_right _ (by omega)
  have hpp : p ≤ p ^ 2 := Nat.le_self_pow (by norm_num) p
  have hp : p ≤ 2 ^ (7 + 3 * L) := by
    have hL2 : L ≤ 2 ^ L := Nat.lt_two_pow_self.le
    calc p ≤ 128 * t ^ 2 * L := hp2
      _ ≤ 2 ^ 7 * (2 ^ L) ^ 2 * 2 ^ L :=
          Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left htL 2)) hL2
      _ = 2 ^ (7 + 3 * L) := by rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf
  have hpt : 2 ^ t * p ^ t ≤ 2 ^ (t * (3 * L + 8)) := by
    calc 2 ^ t * p ^ t ≤ 2 ^ t * (2 ^ (7 + 3 * L)) ^ t :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp t)
      _ = 2 ^ (t * (3 * L + 8)) := by rw [← pow_mul, ← pow_add]; ring_nf
  have hMj : 8 * t * (t * (3 * L + 8)) ≤ p := by
    have h1 : 8 * t * (t * (3 * L + 8)) = t ^ 2 * (24 * L + 64) := by ring
    have h2 : t ^ 2 * (24 * L + 64) ≤ t ^ 2 * (64 * L) := Nat.mul_le_mul_left _ (by omega)
    have h3 : t ^ 2 * (64 * L) = 64 * t ^ 2 * L := by ring
    omega
  have hmiss : 2 ^ t * p ^ t * (8 * t - 1) ^ p ≤ (8 * t) ^ p :=
    (Nat.mul_le_mul_right _ hpt).trans (pow_pred_le _ _ _ (by omega) hMj)
  have hsmall : 2 ^ t * (s * (t - 1) ^ t) ≤ (8 * t) ^ t := by
    calc 2 ^ t * (s * (t - 1) ^ t) ≤ 2 ^ t * (4 ^ t * t ^ t) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hs (Nat.pow_le_pow_left (by omega) _))
      _ = (8 * t) ^ t := by rw [← mul_pow, ← mul_pow]; congr 1; ring
  unfold denseError
  rw [Nat.mul_add, two_mul]
  apply Nat.add_le_add
  · calc
      _ = (2 ^ t * (s * (t - 1) ^ t)) * (8 * t) ^ (p ^ 2 - t) := by ring
      _ ≤ (8 * t) ^ t * (8 * t) ^ (p ^ 2 - t) := Nat.mul_le_mul_right _ hsmall
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le (show t ≤ p ^ 2 by omega)]
  · calc
      _ = (2 ^ t * p ^ t * (8 * t - 1) ^ p) * (8 * t) ^ (p ^ 2 - p) := by ring
      _ ≤ (8 * t) ^ p * (8 * t) ^ (p ^ 2 - p) := Nat.mul_le_mul_right _ hmiss
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le hpp]

/-- At most a 2^(1-t) fraction of random labellings fail to give both a
rejection and a strict decrease from the zero matrix. This holds under
every projection computing the stated copy of POLY. -/
theorem NSeqZ.poly_rare_stalls {l zs : List ((X → Bool) → Bool)} (h : NSeqZ l zs)
    {F : (X → Bool) → Bool} (hF : F ∈ l) (σ : Subst X (Ent p)) {t L : ℕ}
    (ht : 2 ≤ t) (hL : 2 ≤ L) (htL : t ≤ 2 ^ L)
    (hp1 : 64 * t ^ 2 * L < p) (hp2 : p ≤ 128 * t ^ 2 * L)
    (hσ : ∀ Y, F (σ.apply Y) = polyFn p t Y) (hs : l.length + zs.length ≤ 4 ^ t) :
    2 ^ t * (univ.filter fun ψ : Ent p → Fin (8 * t) =>
      polyFn p t (negT ψ) = true ∨
      notVal zs (σ.apply (fun _ => false)) ≤ notVal zs (σ.apply (negT ψ))).card ≤
      2 * (8 * t) ^ (p ^ 2) := by
  classical
  have he := graphError_small ht hL hp1 hs
  obtain ⟨j, hj, _, htail⟩ := h.poly_cut hF σ ht hσ (by omega)
  have hc := (card_union_le _ _).trans (Nat.add_le_add (htail (8 * t) (by omega))
    (bad_card (p := p) (M := 8 * t) t))
  apply le_trans _ (denseError_scale ht hL htL hp1 hp2 hs)
  apply Nat.mul_le_mul_left
  apply le_trans _ hc
  apply card_le_card
  intro ψ hψ
  have hor := (mem_filter.1 hψ).2
  cases hval : polyFn p t (negT ψ)
  · apply mem_union_left
    apply mem_filter.2
    exact ⟨mem_univ _, hval, hj.trans (hor.resolve_left (by simp [hval]))⟩
  · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hval⟩)

end QuantitativeCuts
/-! ## Partially filled matrices

A restriction may fix a background and leave only a chosen set of entries free.
Count positive labels extending the background, allowing repetitions. Bounds on
the largest fibers over one and w+1 entries suffice. No field or independence
hypothesis is needed for this deterministic implication.
-/

section RestrictedTests

open NotTrace

variable {Y P Q : Type} [DecidableEq Y] [Fintype P] [Fintype Q]
  [DecidableEq P] [DecidableEq Q]

/-- On a restricted input, many sufficiently dispersed positives force a
strict drop on most rejected test labels. All counts include multiplicity. -/
theorem NSeqZ.stalls_of_fibers {l zs : List ((X → Bool) → Bool)} (h : NSeqZ l zs)
    {F : (X → Bool) → Bool} (hF : F ∈ l) (σ : Subst X Y)
    (a : P → Y → Bool) (b : Q → Y → Bool) {w α β γ : ℕ} (hw : 1 ≤ w)
    (hpos : ∀ i, F (σ.apply (a i)) = true)
    (hpoint : ∀ e, (univ.filter fun i => a i e = true).card ≤ γ)
    (ha : ∀ D : Finset Y, w + 1 ≤ D.card →
      (univ.filter fun i => ∀ e ∈ D, a i e = true).card ≤ α)
    (hb : ∀ D : Finset Y, w + 1 ≤ D.card →
      (univ.filter fun i => ∀ e ∈ D, b i e = false).card ≤ β)
    (hmass : (l.length + zs.length) * ((w + w) ^ (w + 1) * α) + w * γ < Fintype.card P) :
    (univ.filter fun i => F (σ.apply (b i)) = false ∧
      notVal zs (σ.apply (fun _ => false)) ≤ notVal zs (σ.apply (b i))).card ≤
        (l.length + zs.length) * (w ^ (w + 1) * β) := by
  let j := notVal zs (σ.apply (fun _ => false))
  have hc := (h.cut_mono hF (notVal_lt zs (σ.apply (fun _ => false)))).subst σ
  have hall : (univ.filter fun i => (cut zs j F ∘ σ.apply) (a i) = true) = univ := by
    ext i
    have hle : notVal zs (σ.apply (a i)) ≤ j :=
      h.lex.1 _ _ (subst_le σ (fun _ hbad => by cases hbad))
    simp only [mem_filter, mem_univ, true_and, Function.comp, cut, decide_eq_true_eq,
      hpos, and_true, iff_true]
    exact lt_or_eq_of_le hle
  rcases approx_dichotomy w α β hw a b ha hb hc with hneg | ⟨C, hwC, hC⟩
  · apply le_trans _ hneg
    apply card_le_card
    intro i hi
    obtain ⟨hf, hz⟩ := (mem_filter.1 hi).2
    exact mem_filter.2 ⟨mem_univ _, by simp [Function.comp, cut, hf, Nat.not_lt.2 hz]⟩
  · have hcl : (univ.filter fun i => ∃ e ∈ C, a i e = true).card ≤ w * γ := by
      calc
        _ ≤ (C.biUnion fun e => univ.filter fun i => a i e = true).card := by
          apply card_le_card
          intro i hi
          obtain ⟨e, he, hie⟩ := (mem_filter.1 hi).2
          exact mem_biUnion.2 ⟨e, he, mem_filter.2 ⟨mem_univ _, hie⟩⟩
        _ ≤ ∑ e ∈ C, (univ.filter fun i => a i e = true).card := card_biUnion_le
        _ ≤ ∑ _e ∈ C, γ := sum_le_sum fun e _ => hpoint e
        _ = C.card * γ := by rw [sum_const, smul_eq_mul]
        _ ≤ w * γ := Nat.mul_le_mul_right _ hwC
    change (univ.filter fun i => (cut zs j F ∘ σ.apply) (a i) = true).card ≤ _ at hC
    rw [hall, card_univ] at hC
    exact False.elim (hmass.not_ge (hC.trans (Nat.add_le_add_left hcl _)))

end RestrictedTests
section RejectingEdges

open NotTrace

variable {Y : Type} [DecidableEq Y]

/-- A single free input changes the NOT number while both endpoints reject. -/
def NotTrace.RejectEdge (H : (Y → Bool) → Bool) (Z : (Y → Bool) → ℕ) : Prop :=
  ∃ (y z : Y → Bool) (e : Y), y e = false ∧ z e = true ∧
    (∀ i, i ≠ e → y i = z i) ∧ H y = false ∧ H z = false ∧ Z z < Z y

/-- On the down-set of rejected inputs, a strict drop from zero implies
a strict drop on some edge. This part needs no circuit assumption. -/
theorem NotTrace.RejectEdge.of_drop [Fintype Y] {H : (Y → Bool) → Bool} (hm : Mono H)
    {Z : (Y → Bool) → ℕ} (y : Y → Bool) (hy : H y = false) (hz : Z y < Z (fun _ => false)) :
    RejectEdge H Z := by
  let vec (D : Finset Y) := fun i => decide (i ∈ D)
  have aux (D : Finset Y) : H (vec D) = false → Z (vec D) < Z (fun _ => false) →
      RejectEdge H Z := by
    induction D using Finset.induction_on with
    | empty => simp [vec]
    | @insert e D he ih =>
      intro hD hlt
      have hsub : Le (vec D) (vec (insert e D)) := by
        intro i hi
        simp only [vec, decide_eq_true_eq, mem_insert] at hi ⊢
        exact Or.inr hi
      have hsmall : H (vec D) = false := by
        cases hh : H (vec D) with
        | false => rfl
        | true =>
          have := hm _ _ hsub hh
          rw [hD] at this
          contradiction
      by_cases h : Z (vec (insert e D)) < Z (vec D)
      · refine ⟨vec D, vec (insert e D), e, by simp [vec, he], by simp [vec], ?_,
          hsmall, hD, h⟩
        intro i hi
        simp [vec, hi]
      · exact ih hsmall (lt_of_le_of_lt (Nat.le_of_not_gt h) hlt)
  have hv : vec (univ.filter fun i => y i = true) = y := by
    funext i
    cases hi : y i <;> simp [vec, hi]
  have h := aux (univ.filter fun i => y i = true)
  rw [hv] at h
  exact h hy hz

/-- Any monotone-hard restriction forces a change on a single rejecting edge. -/
theorem NSeqZ.active_edge_of_hard [Fintype Y] {l zs : List ((X → Bool) → Bool)} (h : NSeqZ l zs)
    {F : (X → Bool) → Bool} (hF : F ∈ l) (σ : Subst X Y)
    {H : (Y → Bool) → Bool} (hσ : ∀ y, F (σ.apply y) = H y) (hm : Mono H)
    (hard : ¬ HasMonoCircuit H (l.length + zs.length)) :
    RejectEdge H (notVal zs ∘ σ.apply) := by
  obtain ⟨y, hy, hz⟩ := reject_step h hF σ hσ hard
  exact RejectEdge.of_drop (Z := notVal zs ∘ σ.apply) hm y hy hz

variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]

/-- Finite certificate for an active input. The positive labels have small
fibers and there are more rejected trials than the comparison can reject. -/
theorem NSeqZ.active_edge_of_fibers {l zs : List ((X → Bool) → Bool)} (h : NSeqZ l zs)
    {F : (X → Bool) → Bool} (hF : F ∈ l) (σ : Subst X Y)
    (a : P → Y → Bool) (b : Q → Y → Bool) {w α β γ : ℕ} (hw : 1 ≤ w)
    (hpos : ∀ i, F (σ.apply (a i)) = true)
    (hpoint : ∀ e, (univ.filter fun i => a i e = true).card ≤ γ)
    (ha : ∀ D : Finset Y, w + 1 ≤ D.card →
      (univ.filter fun i => ∀ e ∈ D, a i e = true).card ≤ α)
    (hb : ∀ D : Finset Y, w + 1 ≤ D.card →
      (univ.filter fun i => ∀ e ∈ D, b i e = false).card ≤ β)
    (hmass : (l.length + zs.length) * ((w + w) ^ (w + 1) * α) + w * γ < Fintype.card P)
    [Fintype Y] (hm : Mono (F ∘ σ.apply))
    (hrej : (l.length + zs.length) * (w ^ (w + 1) * β) <
      (univ.filter fun i => F (σ.apply (b i)) = false).card) :
    RejectEdge (F ∘ σ.apply) (notVal zs ∘ σ.apply) := by
  have hc := h.stalls_of_fibers (α := α) (β := β) (γ := γ) hF σ a b hw hpos hpoint ha hb hmass
  by_contra hn
  apply hrej.not_ge
  apply le_trans _ hc
  apply card_le_card
  intro i hi
  have hf := (mem_filter.1 hi).2
  refine mem_filter.2 ⟨mem_univ _, hf, le_of_not_gt ?_⟩
  intro hlt
  exact hn (RejectEdge.of_drop (Z := notVal zs ∘ σ.apply) hm (b i) hf hlt)

end RejectingEdges

/-! ## Packing consumes the remaining profile levels

The change in the binary NOT value is certified by a rejecting path.
A profile can charge that change to a different, shorter integer rank.
This gives a finite tradeoff even when parity does not exhaust the rank.
-/

namespace NotTrace

/-- Every strict drop consumes a level of any rank separating distinct
NOT vectors on comparable inputs. The initial rank has already been paid. -/
theorem RejectPath.rank_lt {zs : List ((X → Bool) → Bool)} {F : (X → Bool) → Bool}
    {x : X → Bool} {k M : ℕ} (hp : RejectPath zs F x k) (R : (X → Bool) → ℕ)
    (lt : ∀ a, R a < M)
    (step : ∀ a b, Le a b → R a ≤ R b ∧ (R a = R b → ∀ z ∈ zs, z a = z b)) :
    R x + k < M := by
  induction hp with
  | stop _ => exact lt _
  | @step a b n _ hab hd _ ih =>
    obtain ⟨hle, he⟩ := step a b hab
    have hne : R a ≠ R b := fun h => hd.ne (eq_notVal_of_agree (he h)).symm
    omega

end NotTrace

section PackingBudget

open NotTrace

variable [Fintype X]

/-- At d+1 NOTs the parity prefix uses 2^d levels. Every rejecting step
above the prefix needs its own additional level. -/
theorem NotProfile.path_budget {l zs : List ((X → Bool) → Bool)} {g M d k : ℕ}
    (hg : NotProfile zs g M) (hn : zs.length = d + 1)
    (h : NSeqZ l zs) {F : (X → Bool) → Bool} (hF : F ∈ l)
    (hpar : ∀ a, weight a ≤ 2 ^ (d + 1) - 3 → (F a = true ↔ weight a % 2 = 0))
    {x : X → Bool} (hx : 2 ^ (d + 1) - 3 ≤ weight x)
    (hp : RejectPath zs F x k) :
    2 ^ d + k ≤ M ∧ k * 2 ^ g ≤ 2 ^ d := by
  obtain ⟨R, bound, lt, step⟩ := hg.rank
  have hr := profile_parity h hF _ hpar R step x
  have hk := hp.rank_lt R lt step
  rw [hn, pow_succ] at bound
  rw [pow_succ] at hr hx
  have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hsum : 2 ^ d + k ≤ M := by omega
  have hprod := Nat.mul_le_mul_right (2 ^ g) hsum
  exact ⟨hsum, by linarith⟩

/-- A monotone-hard block that vanishes at zero can be charged once
per independent copy, even with no missing NOT connections. -/
theorem NotProfile.packing_budget {Y I : Type} [DecidableEq Y] [DecidableEq I] [Fintype I]
    {l zs : List ((X → Bool) → Bool)} {g M d : ℕ}
    (hg : NotProfile zs g M) (hn : zs.length = d + 1)
    (h : NSeqZ l zs) {F : (X → Bool) → Bool} (hF : F ∈ l)
    (hpar : ∀ a, weight a ≤ 2 ^ (d + 1) - 3 → (F a = true ↔ weight a % 2 = 0))
    {σ : Subst X (I × Y)} (hx : 2 ^ (d + 1) - 3 ≤ weight (σ.apply (fun _ => false)))
    {H : (Y → Bool) → Bool} (hp : Packs F σ H) (h0 : H (fun _ => false) = false)
    (hard : ¬ HasMonoCircuit H (l.length + zs.length)) :
    2 ^ d + Fintype.card I ≤ M ∧ Fintype.card I * 2 ^ g ≤ 2 ^ d :=
  hg.path_budget hn h hF hpar hx (hp.path h hF h0 hard)

end PackingBudget

section MatrixBudget

open NotTrace

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

private theorem matrix_pad_high {m : ℕ} (hpm : p ^ 2 ≤ 2 ^ (m - 1) + 1)
    (Y : Ent p → Bool) :
    2 ^ (m - 1) - 3 < weight ((padSubst p m).apply Y) := by
  have hm := three_le_of_sq_le hpm
  have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ', show m - 1 + 1 = m by omega]
  have h3 : 2 ^ 2 ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have := weight_padSubst m Y
  omega

/-- Finite tradeoff for the original FischPoly. The projection is an
explicit assumption, while the path and both budget inequalities are proved. -/
theorem fisch_packed_profile {t m K u L g M : ℕ} (hpm : p ^ 2 ≤ 2 ^ (m - 1) + 1)
    (hu : 2 ≤ u) (hL : 2 ≤ L) (huL : u ≤ 2 ^ L)
    (hq1 : 64 * u ^ 2 * L < q) (hq2 : q ≤ 128 * u ^ 2 * L)
    {l zs : List ((FischIn p m → Bool) → Bool)} (h : NSeqZ l zs)
    (hF : fischFn p t m ∈ l) (hn : zs.length = m - 1) (hg : NotProfile zs g M)
    {σ : Subst (Ent p) (Fin K × Ent q)} (pack : Packs (polyFn p t) σ (polyFn q u)) :
    8 ^ u ≤ 2 * (l.length + zs.length) ∨
      (2 ^ (m - 2) + K ≤ M ∧ K * 2 ^ g ≤ 2 ^ (m - 2)) := by
  rcases fisch_packed_path hpm hu hL huL hq1 hq2 h hF hn pack with hs | ⟨hp, _⟩
  · exact Or.inl hs
  have hm := three_le_of_sq_le hpm
  have hr : m - 1 = m - 2 + 1 := by omega
  refine Or.inr (hg.path_budget (hn.trans hr) h hF ?_ ?_ hp)
  · rw [← hr]
    exact kardesFn_low _ (fun x : FischIn p m → Bool => polyFn p t fun e => x (.inl e))
  · rw [← hr, padLift_apply]
    exact (matrix_pad_high hpm _).le

end MatrixBudget

/-! ## A variant supported on the all-padding-one subcube

The original function remains available when one padding bit is zero.
When all padding bits are one, row 1 can also select ORs of smaller
POLY instances. Their locations may overlap between different selectors.
This is a new function on the same input type, not a packing hypothesis
on the original matrix predicate.
-/

namespace PolyBank

open NotTrace

variable {p : ℕ} [Fact p.Prime]

/-- Row 0 is available to disable the original matrix predicate. Row 1
selects a block size. The remaining cells carry all the data. -/
def cells (p : ℕ) [Fact p.Prime] : Finset (Ent p) :=
  univ \ (({0, 1} : Finset (ZMod p)) ×ˢ univ)

theorem cells_card : (cells p).card = p ^ 2 - 2 * p := by
  unfold cells
  rw [card_sdiff_of_subset (subset_univ _), card_univ, card_ent, card_product,
    card_univ, ZMod.card]
  simp

/-- Each selector has its own field, coefficient count and layout. -/
structure Plan (p : ℕ) [Fact p.Prime] where
  q : ZMod p → ℕ
  prime : ∀ i, (q i).Prime
  degree : ZMod p → ℕ
  copies : ZMod p → ℕ
  loc : ∀ i, (Fin (copies i) × Ent (q i)) ↪ ↥(cells p)

/-- The capacity bound suffices for a layout. No simultaneous disjointness
between selectors is needed. -/
noncomputable def layout {q K : ℕ} [Fact q.Prime] (hfit : K * q ^ 2 ≤ p ^ 2 - 2 * p) :
    (Fin K × Ent q) ↪ ↥(cells p) := by
  let A := Fin K × Ent q
  let B := ↥(cells p)
  have hc : Fintype.card A ≤ Fintype.card B := by
    dsimp only [A, B]
    rw [Fintype.card_prod, Fintype.card_fin, card_ent, Fintype.card_coe, cells_card]
    exact hfit
  exact (Fintype.equivFin A).toEmbedding.trans
    ((Fin.castLEEmb hc).trans (Fintype.equivFin B).symm.toEmbedding)

namespace Plan

variable (A : Plan p)

/-- One selected disjunction, read from the shared data entries. -/
def test (i : ZMod p) (j : Fin (A.copies i)) (Y : Ent p → Bool) : Bool :=
  @polyFn (A.q i) (A.degree i) ⟨A.prime i⟩ (fun e => Y (A.loc i (j, e)).val)

def extra (Y : Ent p → Bool) : Bool :=
  decide (∃ i : ZMod p, Y (1, i) = true ∧ ∃ j, A.test i j Y = true)

theorem extra_mono : Mono A.extra := by
  intro Y Z hyz hY
  simp only [extra, decide_eq_true_eq] at hY ⊢
  obtain ⟨i, hi, j, hj⟩ := hY
  have : Fact (A.q i).Prime := ⟨A.prime i⟩
  refine ⟨i, hyz _ hi, j, ?_⟩
  exact polyFn_mono (p := A.q i) (A.degree i)
    (fun e => Y (A.loc i (j, e)).val) (fun e => Z (A.loc i (j, e)).val) (fun _ he => hyz _ he) hj

def upper (t m : ℕ) (x : FischIn p m → Bool) : Bool :=
  polyFn p t (fun e => x (.inl e)) ||
    (decide (∀ j, x (.inr j) = true) && A.extra (fun e => x (.inl e)))

def patched (t m : ℕ) : (FischIn p m → Bool) → Bool :=
  kardesFn (2 ^ (m - 1) - 3) (A.upper t m)

theorem upper_mono (t m : ℕ) : Mono (A.upper t m) := by
  intro x y hxy hx
  simp only [upper, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
  rcases hx with h | ⟨hpad, h⟩
  · exact Or.inl (polyFn_mono t _ _ (fun e he => hxy (.inl e) he) h)
  · exact Or.inr ⟨fun j => hxy _ (hpad j), A.extra_mono _ _ (fun e he => hxy (.inl e) he) h⟩

/-- Equality with the original on every input outside the distinguished subcube. -/
theorem off_cube {t m : ℕ} (x : FischIn p m → Bool) (j : Fin (2 ^ m - 1 - p ^ 2))
    (hj : x (.inr j) = false) : A.patched t m x = fischFn p t m x := by
  have hn : ¬ ∀ i, x (.inr i) = true := fun h => by have := h j; simp [hj] at this
  simp [patched, fischFn, kardesFn, upper, hn]

theorem on_cube {t m : ℕ} (hpm : p ^ 2 ≤ 2 ^ (m - 1) + 1) (Y : Ent p → Bool) :
    A.patched t m ((padSubst p m).apply Y) = (polyFn p t Y || A.extra Y) := by
  unfold patched
  rw [kardesFn_high _ _ _ (matrix_pad_high hpm Y)]
  simp [upper, Subst.apply, padSubst]

/-- The selected projection fixes two rows, routes one entire product of
matrices, and sets unused cells to zero. -/
noncomputable def select (i : ZMod p) :
    Subst (Ent p) (Fin (A.copies i) × Ent (A.q i)) := by
  classical
  exact fun e =>
    if h : ∃ a, (A.loc i a).val = e then .inl h.choose
    else .inr (decide (e = (1, i)))

private theorem select_rows (i : ZMod p)
    (a : Fin (A.copies i) × Ent (A.q i) → Bool) (x y : ZMod p) (hx : x = 0 ∨ x = 1) :
    (A.select i).apply a (x, y) = decide ((x, y) = (1, i)) := by
  classical
  have hn : ¬ ∃ b, (A.loc i b).val = (x, y) := by
    rintro ⟨b, hb⟩
    have hm := (A.loc i b).property
    rw [hb] at hm
    rcases hx with rfl | rfl <;> simp [cells] at hm
  simp [select, Subst.apply, hn]

private theorem select_data (i : ZMod p)
    (a : Fin (A.copies i) × Ent (A.q i) → Bool) (b : Fin (A.copies i) × Ent (A.q i)) :
    (A.select i).apply a (A.loc i b).val = a b := by
  classical
  have he : ∃ c, (A.loc i c).val = (A.loc i b).val := ⟨b, rfl⟩
  have hc : he.choose = b := (A.loc i).injective (Subtype.ext he.choose_spec)
  simp only [Subst.apply, select, dite_eq_left he, hc]

/-- On this projection the original POLY predicate always rejects. -/
theorem select_rejects (t : ℕ) (i : ZMod p)
    (a : Fin (A.copies i) × Ent (A.q i) → Bool) :
    polyFn p t ((A.select i).apply a) = false := by
  rw [polyFn, decide_eq_false_iff_not]
  rintro ⟨c, hc⟩
  have h := hc 0
  rw [A.select_rows i a 0 _ (Or.inl rfl)] at h
  simp at h

/-- An actual packing for the variant, with no projection assumption. -/
theorem select_packs {t m : ℕ} (hpm : p ^ 2 ≤ 2 ^ (m - 1) + 1) (i : ZMod p) :
    Packs (A.patched t m) (padLift m (A.select i))
      (@polyFn (A.q i) (A.degree i) ⟨A.prime i⟩) := by
  intro a
  rw [padLift_apply, A.on_cube hpm, A.select_rejects, Bool.false_or]
  simp only [extra, decide_eq_true_eq]
  have htag (k : ZMod p) : (A.select i).apply a (1, k) = true ↔ k = i := by
    rw [A.select_rows i a 1 _ (Or.inr rfl)]
    simp
  have hread (j : Fin (A.copies i)) : A.test i j ((A.select i).apply a) =
      @polyFn (A.q i) (A.degree i) ⟨A.prime i⟩ (fun e => a (j, e)) := by
    simp only [test, A.select_data]
  constructor
  · rintro ⟨k, hk, h⟩
    obtain rfl := (htag k).1 hk
    simpa only [hread] using h
  · intro h
    exact ⟨i, (htag i).2 rfl, by simpa only [hread] using h⟩

end Plan
end PolyBank

namespace PolyBank

open NotTrace

variable {p : ℕ} [Fact p.Prime]

/-- Keep the matrix free, leaving exactly one bit of padding at zero. -/
def base (p m : ℕ) (j : Fin (2 ^ m - 1 - p ^ 2)) : Subst (FischIn p m) (Ent p)
  | .inl e => .inl e
  | .inr i => .inr (decide (i ≠ j))

theorem base_high {m : ℕ} (hpm : p ^ 2 ≤ 2 ^ (m - 1))
    (j : Fin (2 ^ m - 1 - p ^ 2)) (Y : Ent p → Bool) :
    2 ^ (m - 1) - 3 < weight ((base p m j).apply Y) := by
  have hm := three_le_of_sq_le (p := p) (m := m) (by omega)
  have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ', show m - 1 + 1 = m by omega]
  have h3 : 2 ^ 2 ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold weight
  calc
    _ < 2 ^ m - 1 - p ^ 2 - 1 := by omega
    _ = (((univ : Finset (Fin (2 ^ m - 1 - p ^ 2))).erase j).map
        (Function.Embedding.inr (α := Ent p))).card := by simp
    _ ≤ _ := by
      apply card_le_card
      intro i hi
      obtain ⟨k, hk, rfl⟩ := mem_map.1 hi
      exact mem_filter.2 ⟨mem_univ _, by simpa [Subst.apply, base] using (mem_erase.1 hk).1⟩

namespace Plan

variable (A : Plan p)

/-- The upper function retains a projection of the full original POLY. -/
theorem base_upper (t m : ℕ) (j : Fin (2 ^ m - 1 - p ^ 2)) :
    A.upper t m ∘ (base p m j).apply = polyFn p t := by
  funext Y
  have hn : ¬ ∀ i, (base p m j).apply Y (.inr i) = true := by
    intro h
    have := h j
    simp [base, Subst.apply] at this
  simp only [Function.comp, upper, decide_eq_false hn, Bool.false_and, Bool.or_false]
  rfl

/-- The m-2 lower bound for the variant is inherited from the original seed. -/
theorem patched_sharp {t L m s : ℕ} (ht : 2 ≤ t) (hL : 2 ≤ L) (htL : t ≤ 2 ^ L)
    (hp1 : 64 * t ^ 2 * L < p) (hp2 : p ≤ 128 * t ^ 2 * L)
    (hpm : p ^ 2 ≤ 2 ^ (m - 1))
    (hc : HasNegCircuit (A.patched t m) s (m - 2)) : 8 ^ t ≤ 2 * s := by
  have hm := three_le_of_sq_le (p := p) (m := m) (by omega)
  have hr : m - 1 = m - 2 + 1 := by omega
  have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ', show m - 1 + 1 = m by omega]
  have h3 : 2 ^ 2 ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  let j : Fin (2 ^ m - 1 - p ^ 2) := ⟨0, by omega⟩
  have hh := base_high hpm j
  rw [hr] at hh
  unfold patched at hc
  rw [hr] at hc
  have hc' := kardesFn_restrict hc (base p m j) hh
  rw [A.base_upper] at hc'
  exact poly_exp_sharp t L _ ht hL htL hp1 hp2 hc'

/-- The extra tests do not alter the minimum number of inversions. -/
theorem patched_inversions (t m : ℕ) (hpm : p ^ 2 ≤ 2 ^ (m - 1)) :
    (∃ s, HasNegCircuit (A.patched t m) s (m - 2)) ∧
    ∀ s k, HasNegCircuit (A.patched t m) s k → m - 2 ≤ k := by
  have hm := three_le_of_sq_le (p := p) (m := m) (by omega)
  have hr : m - 1 = m - 2 + 1 := by omega
  have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ', show m - 1 + 1 = m by omega]
  have h3 : 2 ^ 2 ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcard := card_fischIn (p := p) (m := m) (by omega)
  constructor
  · obtain ⟨l, hl, hF⟩ := kardesFn_circuit (A.upper_mono t m) (r := m - 2) (by omega)
    refine ⟨l.length, l, m - 2, hl, ?_, le_rfl, le_rfl⟩
    unfold patched
    rwa [hr]
  · intro s k hc
    unfold patched at hc
    rw [hr] at hc
    exact kardesFn_not_count (by omega) (by rw [hcard, ← hr]; omega) hc

end Plan
end PolyBank

namespace PolyBank

open NotTrace

variable {p : ℕ} [Fact p.Prime]

namespace Plan

variable (A : Plan p)

/-- Pick any one scale after seeing the program. Either its size pays
for monotone POLY, or all the copies at this scale charge the profile. -/
theorem selected_budget {t m g M : ℕ} (hpm : p ^ 2 ≤ 2 ^ (m - 1) + 1)
    {l zs : List ((FischIn p m → Bool) → Bool)} (h : NSeqZ l zs)
    (hF : A.patched t m ∈ l) (hn : zs.length = m - 1) (hg : NotProfile zs g M)
    (i : ZMod p) {L : ℕ} (hu : 2 ≤ A.degree i) (hL : 2 ≤ L) (huL : A.degree i ≤ 2 ^ L)
    (hq1 : 64 * (A.degree i) ^ 2 * L < A.q i) (hq2 : A.q i ≤ 128 * (A.degree i) ^ 2 * L) :
    8 ^ A.degree i ≤ 2 * (l.length + zs.length) ∨
      (RejectPath zs (A.patched t m) ((padLift m (A.select i)).apply (fun _ => false))
        (A.copies i) ∧
        2 ^ (m - 2) + A.copies i ≤ M ∧ A.copies i * 2 ^ g ≤ 2 ^ (m - 2)) := by
  have : Fact (A.q i).Prime := ⟨A.prime i⟩
  by_cases hc : HasMonoCircuit (polyFn (A.q i) (A.degree i)) (l.length + zs.length)
  · exact Or.inl (poly_exp_sharp _ L _ hu hL huL hq1 hq2 hc)
  have hp := (A.select_packs (t := t) hpm i).path h hF (polyFn_false (A.degree i)) hc
  rw [Fintype.card_fin] at hp
  have hm := three_le_of_sq_le hpm
  have hr : m - 1 = m - 2 + 1 := by omega
  refine Or.inr ⟨hp, hg.path_budget (hn.trans hr) h hF ?_ ?_ hp⟩
  · rw [← hr]
    exact kardesFn_low _ (A.upper t m)
  · rw [← hr, padLift_apply]
    exact (matrix_pad_high hpm _).le

end Plan

/-- Least prime in the sharp interval for a positive coefficient count. -/
private theorem prime_exists (u : ℕ) (hu : 2 ≤ u) :
    ∃ q, q.Prime ∧ 64 * u ^ 2 * (Nat.log 2 u + 1) < q ∧
      q ≤ 128 * u ^ 2 * (Nat.log 2 u + 1) := by
  obtain ⟨q, hq, h1, h2⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (64 * u ^ 2 * (Nat.log 2 u + 1)) (by positivity)
  exact ⟨q, hq, h1, by linarith⟩

noncomputable def field (u : ℕ) (hu : 2 ≤ u) : ℕ := Nat.find (prime_exists u hu)

theorem field_spec (u : ℕ) (hu : 2 ≤ u) :
    (field u hu).Prime ∧ 64 * u ^ 2 * (Nat.log 2 u + 1) < field u hu ∧
      field u hu ≤ 128 * u ^ 2 * (Nat.log 2 u + 1) :=
  Nat.find_spec (prime_exists u hu)

/-- Selector i requests i.val + 2 coefficients. Large scales with zero
copies are harmless. The selector is a matrix entry, not an extra input. -/
def width (i : ZMod p) := i.val + 2

theorem width_ge (i : ZMod p) : 2 ≤ width i := by unfold width; omega

noncomputable def modulus (i : ZMod p) := field (width i) (width_ge i)

def capacity (p q : ℕ) := (p ^ 2 - 2 * p) / q ^ 2

/-- All full-capacity layouts work. In particular no random choices or
unproved disjoint packing of the original POLY predicate are required. -/
abbrev Routes (p : ℕ) [Fact p.Prime] :=
  ∀ i : ZMod p, (Fin (capacity p (modulus i)) × Ent (modulus i)) ↪ ↥(cells p)

noncomputable def routes (p : ℕ) [Fact p.Prime] : Routes p := by
  intro i
  have : Fact (modulus i).Prime := ⟨(field_spec (width i) (width_ge i)).1⟩
  exact layout (Nat.div_mul_le_self _ _)

noncomputable def full (r : Routes p) : Plan p where
  q := modulus
  prime i := (field_spec (width i) (width_ge i)).1
  degree := width
  copies i := capacity p (modulus i)
  loc := r

/-- For every scale, a size bound or a capacity bound in the same circuit. -/
theorem full_budget (r : Routes p) {t m g M : ℕ} (hpm : p ^ 2 ≤ 2 ^ (m - 1) + 1)
    {l zs : List ((FischIn p m → Bool) → Bool)} (h : NSeqZ l zs)
    (hF : (full r).patched t m ∈ l) (hn : zs.length = m - 1) (hg : NotProfile zs g M)
    (i : ZMod p) :
    8 ^ width i ≤ 2 * (l.length + zs.length) ∨
      (2 ^ (m - 2) + capacity p (modulus i) ≤ M ∧
        capacity p (modulus i) * 2 ^ g ≤ 2 ^ (m - 2)) := by
  have hu := width_ge i
  have hL : 2 ≤ Nat.log 2 (width i) + 1 := by
    have := Nat.log_pos (by norm_num : 1 < 2) hu
    omega
  have huL : width i ≤ 2 ^ (Nat.log 2 (width i) + 1) :=
    (Nat.lt_pow_succ_log_self (by norm_num) _).le
  obtain ⟨_, h1, h2⟩ := field_spec (width i) hu
  rcases (full r).selected_budget hpm h hF hn hg i hu hL huL h1 h2 with hs | ⟨_, hk⟩
  · exact Or.inl hs
  · exact Or.inr hk

end PolyBank

namespace PolyBank

/-- Eliminate integer division in the copy count. If the selected scale
is too large to fit twice, the minimum in the conclusion handles it. -/
private theorem capacity_bound {p q B G : ℕ} (hp : 4 ≤ p) (hq : 0 < q)
    (hB : B ≤ p ^ 2) (hk : capacity p q * G ≤ B) :
    min G B ≤ 4 * q ^ 2 := by
  by_cases h : B ≤ 4 * q ^ 2
  · exact (min_le_right _ _).trans h
  have hd : B ≤ 2 * (p ^ 2 - 2 * p) := by
    have : 4 * p ≤ p ^ 2 := by nlinarith
    omega
  have hdiv : p ^ 2 - 2 * p < (capacity p q + 1) * q ^ 2 := by
    exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < q ^ 2)).1 (Nat.lt_succ_self _)
  have hc : B ≤ 4 * (capacity p q * q ^ 2) := by
    rw [Nat.add_mul, one_mul] at hdiv
    omega
  have hpos : 0 < capacity p q := by
    by_contra! hz
    rw [show capacity p q = 0 by omega, zero_mul] at hc
    omega
  apply (min_le_left G B).trans
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc
    _ ≤ B := hk
    _ ≤ 4 * (capacity p q * q ^ 2) := hc
    _ = _ := by ring

/-- The coefficient count is chosen after seeing the circuit size. -/
def target (s : ℕ) := Nat.log 8 (2 * s) + 2

theorem target_large (s : ℕ) : 2 * s < 8 ^ target s := by
  apply lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num : 1 < 8) (2 * s))
  exact Nat.pow_le_pow_right (by norm_num) (by unfold target; omega)

def allowance (u : ℕ) := 65536 * u ^ 4 * (Nat.log 2 u + 1) ^ 2

/-- Explicit tradeoff at m-1 NOTs for the variant. It assumes neither
a projection nor a bound on the number of visible connections. The profile
parameter g measures the actual saving certified by the response tables. -/
theorem full_tradeoff {p : ℕ} [Fact p.Prime] (r : Routes p) {t m g M : ℕ}
    (hp : 4 ≤ p) (hB : 2 ^ (m - 2) ≤ p ^ 2) (hpm : p ^ 2 ≤ 2 ^ (m - 1) + 1)
    {l zs : List ((FischIn p m → Bool) → Bool)} (h : NSeqZ l zs)
    (hF : (full r).patched t m ∈ l) (hn : zs.length = m - 1) (hg : NotProfile zs g M) :
    min (2 ^ g) (2 ^ (m - 2)) ≤ allowance (target (l.length + zs.length)) := by
  let u := target (l.length + zs.length)
  have hu : 2 ≤ u := by unfold u target; omega
  by_cases hbig : p ≤ u
  · apply (min_le_right _ _).trans
    apply hB.trans
    have hpow : p ^ 2 ≤ u ^ 4 :=
      (Nat.pow_le_pow_left hbig 2).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
    have hc : u ^ 4 ≤ 65536 * u ^ 4 := Nat.le_mul_of_pos_left _ (by norm_num)
    unfold allowance
    exact hpow.trans (hc.trans (Nat.le_mul_of_pos_right _ (by positivity)))
  let i : ZMod p := ((u - 2 : ℕ) : ZMod p)
  have hi : width i = u := by
    unfold width i
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    omega
  rcases full_budget r hpm h hF hn hg i with hs | ⟨_, hk⟩
  · rw [hi] at hs
    exact False.elim ((target_large (l.length + zs.length)).not_ge hs)
  have hspec := field_spec (width i) (width_ge i)
  have hq : 0 < modulus i := hspec.1.pos
  have hq' : modulus i ≤ 128 * u ^ 2 * (Nat.log 2 u + 1) := by
    rw [← hi]
    exact hspec.2.2
  apply (capacity_bound hp hq hB hk).trans
  calc
    _ ≤ 4 * (128 * u ^ 2 * (Nat.log 2 u + 1)) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq' _)
    _ = allowance u := by unfold allowance; ring

end PolyBank

/-! ## Simultaneous projections of one rejecting trace -/

namespace NotTrace

/-- View any rejecting path as a set of comparable inputs, preserving both
its cardinality and its starting point. -/
theorem RejectPath.trace {zs : List ((X → Bool) → Bool)} {F : (X → Bool) → Bool}
    {x : X → Bool} {k : ℕ} (hp : RejectPath zs F x k) :
    ∃ S : Finset (X → Bool), Trace zs S ∧ S.card = k + 1 ∧ x ∈ S ∧
      ∀ a ∈ S, Le x a ∧ F a = false ∧ notVal zs a ≤ notVal zs x := by
  classical
  induction hp with
  | @stop a ha =>
    refine ⟨{a}, ?_, by simp, by simp, ?_⟩
    · constructor
      · intro x hx y hy
        obtain rfl := mem_singleton.1 hx
        obtain rfl := mem_singleton.1 hy
        exact Or.inl (fun _ h => h)
      · intro x hx y hy _
        exact (mem_singleton.1 hx).trans (mem_singleton.1 hy).symm
    · intro x hx
      obtain rfl := mem_singleton.1 hx
      exact ⟨fun _ h => h, ha, le_rfl⟩
  | @step a b n ha hab hd _ ih =>
    obtain ⟨S, ht, hc, _, hall⟩ := ih
    have hlt (x) (hx : x ∈ S) : Le a x ∧ notVal zs x < notVal zs a :=
      ⟨fun i hi => (hall x hx).1 i (hab i hi), lt_of_le_of_lt (hall x hx).2.2 hd⟩
    have hn : a ∉ S := fun h => (Nat.lt_irrefl _) (hlt a h).2
    refine ⟨insert a S, ?_, by rw [card_insert_of_notMem hn, hc], mem_insert_self _ _, ?_⟩
    · constructor
      · intro x hx y hy
        rcases mem_insert.1 hx with rfl | hxS <;> rcases mem_insert.1 hy with rfl | hyS
        · exact Or.inl (fun _ h => h)
        · exact Or.inl (hlt _ hyS).1
        · exact Or.inr (hlt _ hxS).1
        · exact ht.1 _ hxS _ hyS
      · intro x hx y hy he
        rcases mem_insert.1 hx with rfl | hxS <;> rcases mem_insert.1 hy with rfl | hyS
        · rfl
        · exact False.elim ((hlt _ hyS).2.ne he.symm)
        · exact False.elim ((hlt _ hxS).2.ne he)
        · exact ht.2 _ hxS _ hyS he
    · intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact ⟨fun _ h => h, ha, le_rfl⟩
      · exact ⟨(hlt _ hx).1, (hall x hx).2.1, (hlt _ hx).2.le⟩

/-- A set of outputs must realize many distinct words on the same trace.
The complementary outputs have at most 2^length possible values. -/
theorem Trace.projection {zs : List ((X → Bool) → Bool)} {S : Finset (X → Bool)}
    (ht : Trace zs S) (block rest : List ((X → Bool) → Bool))
    (cover : ∀ z ∈ zs, z ∈ block ∨ z ∈ rest) :
    S.card ≤ 2 ^ rest.length * (S.image (notVal block)).card := by
  classical
  refine count_fibres S (notVal rest) _ _ (fun x _ => notVal_lt _ x) ?_
  intro i
  let T := S.filter fun x => notVal rest x = i
  have hm : ∀ x ∈ T, x ∈ S ∧ notVal rest x = i := fun _ hx => mem_filter.1 hx
  have hi : Set.InjOn (notVal block) (T : Set (X → Bool)) := by
    intro x hx y hy he
    have hr := (hm x hx).2.trans (hm y hy).2.symm
    apply ht.2 x (hm x hx).1 y (hm y hy).1
    apply eq_notVal_of_agree
    intro z hz
    rcases cover z hz with hb | ho
    · exact agree_of_value _ _ _ he z hb
    · exact agree_of_value _ _ _ hr z ho
  change T.card ≤ _
  rw [← card_image_of_injOn hi]
  exact card_le_card (image_mono _ (filter_subset _ _))

/-- The order of quantifiers matters. One chain works for every group
of NOT gates, even when the group is chosen after seeing the chain. -/
theorem RejectPath.projections {zs : List ((X → Bool) → Bool)} {F : (X → Bool) → Bool}
    {x : X → Bool} {k : ℕ} (hp : RejectPath zs F x k) :
    ∃ S : Finset (X → Bool), Trace zs S ∧ S.card = k + 1 ∧ x ∈ S ∧
      (∀ a ∈ S, Le x a ∧ F a = false) ∧
      ∀ block rest : List ((X → Bool) → Bool), (∀ z ∈ zs, z ∈ block ∨ z ∈ rest) →
        k + 1 ≤ 2 ^ rest.length * (S.image (notVal block)).card := by
  obtain ⟨S, ht, hc, hx, hall⟩ := hp.trace
  refine ⟨S, ht, hc, hx, fun a ha => ⟨(hall a ha).1, (hall a ha).2.1⟩, ?_⟩
  intro block rest cover
  rw [← hc]
  exact ht.projection block rest cover

end NotTrace

namespace PolyBank

open NotTrace

variable {p : ℕ} [Fact p.Prime]

private theorem long_trace (i : ZMod p) (hp : 4 ≤ p) {B : ℕ} (hB : B ≤ p ^ 2) :
    2 * B < (capacity p (modulus i) + 1) * allowance (width i) := by
  have hd : B ≤ 2 * (p ^ 2 - 2 * p) := by
    have : 4 * p ≤ p ^ 2 := by nlinarith
    omega
  have hspec := field_spec (width i) (width_ge i)
  have hq : 0 < modulus i := hspec.1.pos
  have hdiv : p ^ 2 - 2 * p < (capacity p (modulus i) + 1) * (modulus i) ^ 2 :=
    (Nat.div_lt_iff_lt_mul (by positivity : 0 < (modulus i) ^ 2)).1 (Nat.lt_succ_self _)
  have hq' : 4 * (modulus i) ^ 2 ≤ allowance (width i) := by
    calc
      _ ≤ 4 * (128 * (width i) ^ 2 * (Nat.log 2 (width i) + 1)) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hspec.2.2 _)
      _ = _ := by unfold allowance; ring
  calc
    _ < 4 * ((capacity p (modulus i) + 1) * (modulus i) ^ 2) := by omega
    _ = (capacity p (modulus i) + 1) * (4 * (modulus i) ^ 2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hq'

/-- One high, rejecting chain works simultaneously for every group of NOTs.
No profile or missing connection assumption. The target must fit in the
selector range, which holds eventually for polynomial-size programs. -/
theorem full_trace (r : Routes p) {t m : ℕ}
    (hp : 4 ≤ p) (hB : 2 ^ (m - 2) ≤ p ^ 2) (hpm : p ^ 2 ≤ 2 ^ (m - 1) + 1)
    {l zs : List ((FischIn p m → Bool) → Bool)} (h : NSeqZ l zs)
    (hF : (full r).patched t m ∈ l) (hn : zs.length = m - 1)
    (hfit : target (l.length + zs.length) ≤ p + 1) :
    ∃ S : Finset (FischIn p m → Bool), Trace zs S ∧
      (∀ a ∈ S, (∀ j, a (.inr j) = true) ∧ (full r).patched t m a = false) ∧
      2 ^ zs.length < S.card * allowance (target (l.length + zs.length)) ∧
      ∀ block rest : List ((FischIn p m → Bool) → Bool),
        block.length + rest.length = zs.length → (∀ z ∈ zs, z ∈ block ∨ z ∈ rest) →
        2 ^ block.length < (S.image (notVal block)).card * allowance (target (l.length + zs.length)) := by
  let u := target (l.length + zs.length)
  have hu : 2 ≤ u := by unfold u target; omega
  let i : ZMod p := ((u - 2 : ℕ) : ZMod p)
  have hi : width i = u := by
    unfold width i
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    omega
  have hw := width_ge i
  have hL : 2 ≤ Nat.log 2 (width i) + 1 := by
    have := Nat.log_pos (by norm_num : 1 < 2) hw
    omega
  have hwL : width i ≤ 2 ^ (Nat.log 2 (width i) + 1) :=
    (Nat.lt_pow_succ_log_self (by norm_num) _).le
  obtain ⟨_, h1, h2⟩ := field_spec (width i) hw
  rcases (full r).selected_budget hpm h hF hn h.fullProfile i hw hL hwL h1 h2 with hs | ⟨path, _⟩
  · change 8 ^ width i ≤ _ at hs
    rw [hi] at hs
    exact False.elim ((target_large (l.length + zs.length)).not_ge hs)
  obtain ⟨S, ht, hc, _, hall⟩ := path.trace
  have hm := three_le_of_sq_le hpm
  have hcount : 2 ^ zs.length < S.card * allowance u := by
    rw [hn, show m - 1 = m - 2 + 1 by omega, pow_succ', hc, ← hi]
    exact long_trace i hp hB
  refine ⟨S, ht, ?_, hcount, ?_⟩
  · intro a ha
    exact ⟨fun j => (hall a ha).1 (.inr j) rfl, (hall a ha).2.1⟩
  · intro block rest hlen cover
    have hproj := ht.projection block rest cover
    have he := lt_of_lt_of_le hcount (Nat.mul_le_mul_right (allowance u) hproj)
    rw [← hlen, pow_add, Nat.mul_comm (2 ^ block.length), Nat.mul_assoc] at he
    exact Nat.lt_of_mul_lt_mul_left he

end PolyBank

namespace PolyBank

open NotTrace

/-- A single copy survives when all other blocks of the selected scale
are zero. This projection may be used for ordinary circuit size as well. -/
theorem full_projects {p : ℕ} [Fact p.Prime] (r : Routes p) {t m : ℕ}
    (hpm : p ^ 2 ≤ 2 ^ (m - 1) + 1) (i : ZMod p)
    (hfit : (modulus i) ^ 2 ≤ p ^ 2 - 2 * p) :
    ∃ σ : Subst (FischIn p m) (Ent (modulus i)), ∀ Y,
      (full r).patched t m (σ.apply Y) =
        @polyFn (modulus i) (width i) ⟨(field_spec _ (width_ge i)).1⟩ Y := by
  have : Fact (modulus i).Prime := ⟨(field_spec (width i) (width_ge i)).1⟩
  have hq : 0 < modulus i := (field_spec (width i) (width_ge i)).1.pos
  have hk : 1 ≤ capacity p (modulus i) := by
    exact (Nat.le_div_iff_mul_le (by positivity : 0 < (modulus i) ^ 2)).2 (by simpa using hfit)
  let a : Fin (capacity p (modulus i)) × Ent (modulus i) → Bool := fun _ => false
  let j : Fin (capacity p (modulus i)) := ⟨0, hk⟩
  refine ⟨slot (padLift m ((full r).select i)) a j, fun Y => ?_⟩
  exact slot_value ((full r).select_packs (t := t) hpm i) a
    (fun _ => polyFn_false (p := modulus i) (width i)) j Y

end PolyBank

/-! ## Shattering NOT positions on a single trace

A finite Sauer--Shelah argument for the actual list of NOT outputs.
The recursion counts subsets of fewer than d positions among h. No
independence or distinctness of the functions labelling the gates is assumed.
-/

namespace NotTrace

def smallSets : ℕ → ℕ → ℕ
  | _, 0 => 0
  | 0, _ + 1 => 1
  | h + 1, d + 1 => smallSets h (d + 1) + smallSets h d

def Realizes (S : Finset (X → Bool)) (zs : List ((X → Bool) → Bool)) (d : ℕ) : Prop :=
  ∃ bs, List.Sublist bs zs ∧ bs.length = d ∧ (S.image (notVal bs)).card = 2 ^ d

private def halfWords (S : Finset (X → Bool)) (z : (X → Bool) → Bool)
    (zs : List ((X → Bool) → Bool)) (b : Bool) : Finset ℕ :=
  (S.filter fun x => z x = b).image (notVal zs)

private theorem half_mem {S : Finset (X → Bool)} {z : (X → Bool) → Bool}
    {zs : List ((X → Bool) → Bool)} {b : Bool} {i : ℕ} :
    i ∈ halfWords S z zs b ↔ ∃ x ∈ S, z x = b ∧ notVal zs x = i := by
  simp only [halfWords, mem_image, mem_filter, and_assoc]

private theorem split_words (S : Finset (X → Bool)) (z : (X → Bool) → Bool)
    (zs : List ((X → Bool) → Bool)) :
    (S.image (notVal (z :: zs))).card =
      (halfWords S z zs false).card + (halfWords S z zs true).card := by
  let A := halfWords S z zs false
  let B := halfWords S z zs true
  let f := fun i : ℕ => 2 * i
  let g := fun i : ℕ => 2 * i + 1
  have he : S.image (notVal (z :: zs)) = A.image f ∪ B.image g := by
    ext v
    constructor
    · intro hv
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
      cases h : z x with
      | false =>
        exact mem_union_left _ (mem_image.2
          ⟨_, half_mem.2 ⟨x, hx, h, rfl⟩, by simp [notVal, h, f]⟩)
      | true =>
        exact mem_union_right _ (mem_image.2
          ⟨_, half_mem.2 ⟨x, hx, h, rfl⟩, by simp [notVal, h, g]⟩)
    · intro hv
      rcases mem_union.1 hv with ha | hb
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
        obtain ⟨x, hx, hz, rfl⟩ := half_mem.1 hi
        exact mem_image.2 ⟨x, hx, by simp [notVal, hz, f]⟩
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 hb
        obtain ⟨x, hx, hz, rfl⟩ := half_mem.1 hi
        exact mem_image.2 ⟨x, hx, by simp [notVal, hz, g]⟩
  have hd : Disjoint (A.image f) (B.image g) := by
    rw [disjoint_left]
    intro i hi hj
    obtain ⟨a, _, ha⟩ := mem_image.1 hi
    obtain ⟨b, _, hb⟩ := mem_image.1 hj
    unfold f at ha
    unfold g at hb
    omega
  have hf : Function.Injective f := by intro i j h; unfold f at h; omega
  have hg : Function.Injective g := by intro i j h; unfold g at h; omega
  rw [he, card_union_of_disjoint hd, card_image_of_injective _ hf, card_image_of_injective _ hg]

private theorem nil_words (S : Finset (X → Bool)) :
    S.image (notVal ([] : List ((X → Bool) → Bool))) ⊆ {0} := by
  intro i hi
  obtain ⟨x, _, rfl⟩ := mem_image.1 hi
  exact mem_singleton.2 rfl

private theorem realize_zero {S : Finset (X → Bool)} (zs : List ((X → Bool) → Bool))
    (h : 0 < (S.image (notVal zs)).card) : Realizes S zs 0 := by
  obtain ⟨i, hi⟩ := card_pos.1 h
  obtain ⟨x, hx, _⟩ := mem_image.1 hi
  refine ⟨[], by simp, rfl, ?_⟩
  have hm : 0 ∈ S.image (notVal []) := mem_image.2 ⟨x, hx, rfl⟩
  have he := Finset.Subset.antisymm (nil_words S) (singleton_subset_iff.2 hm)
  rw [he, card_singleton, pow_zero]

/-- More words than subsets of fewer than d positions force a sublist
of d gates realizing all 2^d patterns on the same input set. -/
theorem realizes_of_many (zs : List ((X → Bool) → Bool)) (S : Finset (X → Bool)) (d : ℕ)
    (h : smallSets zs.length d < (S.image (notVal zs)).card) : Realizes S zs d := by
  classical
  induction zs generalizing S d with
  | nil =>
    cases d with
    | zero => exact realize_zero [] h
    | succ d =>
      have hc := card_le_card (nil_words S)
      rw [card_singleton] at hc
      exact False.elim ((show 1 < _ from h).not_ge hc)
  | cons z zs ih =>
    cases d with
    | zero => exact realize_zero _ h
    | succ d =>
      by_cases htail : smallSets zs.length (d + 1) < (S.image (notVal zs)).card
      · obtain ⟨bs, hs, hl, hw⟩ := ih S _ htail
        exact ⟨bs, hs.cons z, hl, hw⟩
      let A := halfWords S z zs false
      let B := halfWords S z zs true
      let T := S.filter fun x => z x = false ∧ notVal zs x ∈ B
      have hu : A ∪ B ⊆ S.image (notVal zs) := by
        intro i hi
        rcases mem_union.1 hi with ha | hb
        · obtain ⟨x, hx, _, he⟩ := half_mem.1 ha
          exact mem_image.2 ⟨x, hx, he⟩
        · obtain ⟨x, hx, _, he⟩ := half_mem.1 hb
          exact mem_image.2 ⟨x, hx, he⟩
      have hn : A ∩ B ⊆ T.image (notVal zs) := by
        intro i hi
        obtain ⟨ha, hb⟩ := mem_inter.1 hi
        obtain ⟨x, hx, hz, rfl⟩ := half_mem.1 ha
        exact mem_image.2 ⟨x, mem_filter.2 ⟨hx, hz, hb⟩, rfl⟩
      have ht : smallSets zs.length d < (T.image (notVal zs)).card := by
        rw [List.length_cons, smallSets, split_words] at h
        have hsum : (S.image (notVal zs)).card + (T.image (notVal zs)).card ≥
            A.card + B.card := by
          rw [← card_union_add_card_inter A B]
          exact Nat.add_le_add (card_le_card hu) (card_le_card hn)
        change _ < A.card + B.card at h
        omega
      obtain ⟨bs, hs, hl, hw⟩ := ih T d ht
      refine ⟨z :: bs, hs.cons_cons z, by simp [hl], ?_⟩
      have both (b : Bool) : T.image (notVal bs) ⊆ halfWords S z bs b := by
        intro i hi
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hi
        obtain ⟨hxs, hz, hb⟩ := mem_filter.1 hx
        cases b with
        | false => exact half_mem.2 ⟨x, hxs, hz, rfl⟩
        | true =>
          obtain ⟨y, hy, hzy, he⟩ := half_mem.1 hb
          exact half_mem.2 ⟨y, hy, hzy, eq_notVal_of_agree
            (fun v hv => agree_of_value zs y x he v (hs.subset hv))⟩
      have hupp : S.image (notVal (z :: bs)) ⊆ range (2 ^ (d + 1)) := by
        intro i hi
        obtain ⟨x, _, rfl⟩ := mem_image.1 hi
        exact mem_range.2 (by simpa [hl] using notVal_lt (z :: bs) x)
      apply Nat.le_antisymm
      · exact (card_le_card hupp).trans (card_range _).le
      · rw [split_words, pow_succ, Nat.mul_two, ← hw]
        exact Nat.add_le_add (card_le_card (both false)) (card_le_card (both true))

/-- Shattering bound for any chosen block on a trace. -/
theorem Trace.realizes {zs : List ((X → Bool) → Bool)} {S : Finset (X → Bool)}
    (ht : Trace zs S) (block rest : List ((X → Bool) → Bool))
    (cover : ∀ z ∈ zs, z ∈ block ∨ z ∈ rest) {d : ℕ}
    (h : 2 ^ rest.length * smallSets block.length d < S.card) :
    Realizes S block d :=
  realizes_of_many block S d
    (Nat.lt_of_mul_lt_mul_left (h.trans_le (ht.projection block rest cover)))

end NotTrace

/-! ## Counting full binary subtrees on specified levels

Read the gates here in the order in which the tree branches. A zero in a
mask chooses just one child, which may depend on the selected prefix.
A one requires both children with the very same remaining mask. Thus each
unselected output is determined by the selected outputs preceding it.
For a program pass zs.reverse so the earliest NOT branches first.
-/

namespace NotTrace

private def prependMasks (A B : Finset (List Bool)) : Finset (List Bool) :=
  A.image (List.cons false) ∪ B.image (List.cons true)

private theorem card_prependMasks (A B : Finset (List Bool)) :
    (prependMasks A B).card = A.card + B.card := by
  have hd : Disjoint (A.image (List.cons false)) (B.image (List.cons true)) := by
    rw [disjoint_left]
    intro i hi hj
    obtain ⟨a, _, rfl⟩ := mem_image.1 hi
    obtain ⟨b, _, he⟩ := mem_image.1 hj
    cases he
  have hi (b : Bool) : Function.Injective (List.cons b : List Bool → List Bool) :=
    fun _ _ he => (List.cons.inj he).2
  rw [prependMasks, card_union_of_disjoint hd,
    card_image_of_injective _ (hi false), card_image_of_injective _ (hi true)]

/-- Masks of full binary subtrees with prescribed branching positions.
At a skipped position either child suffices. At a selected position
both children must admit the same suffix mask. -/
def countdowns : List ((X → Bool) → Bool) → Finset (X → Bool) → Finset (List Bool)
  | [], S => if S.card = 0 then ∅ else {[]}
  | z :: zs, S =>
    let A := countdowns zs (S.filter fun x => z x = false)
    let B := countdowns zs (S.filter fun x => z x = true)
    prependMasks (A ∪ B) (A ∩ B)

theorem countdown_skip (z : (X → Bool) → Bool) (zs : List ((X → Bool) → Bool))
    (S : Finset (X → Bool)) (w : List Bool) :
    false :: w ∈ countdowns (z :: zs) S ↔
      w ∈ countdowns zs (S.filter fun x => z x = false) ∨
      w ∈ countdowns zs (S.filter fun x => z x = true) := by
  simp [countdowns, prependMasks]

theorem countdown_split (z : (X → Bool) → Bool) (zs : List ((X → Bool) → Bool))
    (S : Finset (X → Bool)) (w : List Bool) :
    true :: w ∈ countdowns (z :: zs) S ↔
      w ∈ countdowns zs (S.filter fun x => z x = false) ∧
      w ∈ countdowns zs (S.filter fun x => z x = true) := by
  simp [countdowns, prependMasks]

/-- Exact count, including the empty mask on a nonempty family.
Different witnesses for the same mask are counted only once. -/
theorem card_countdowns (zs : List ((X → Bool) → Bool)) (S : Finset (X → Bool)) :
    (countdowns zs S).card = (S.image (notVal zs)).card := by
  induction zs generalizing S with
  | nil =>
    by_cases h : S.card = 0
    · have he := Finset.card_eq_zero.1 h
      simp [countdowns, he]
    obtain ⟨x, hx⟩ := card_pos.1 (Nat.pos_of_ne_zero h)
    have hm : 0 ∈ S.image (notVal []) := mem_image.2 ⟨x, hx, rfl⟩
    have he := Finset.Subset.antisymm (nil_words S) (singleton_subset_iff.2 hm)
    simp only [countdowns, ite_eq_right h, he, card_singleton]
  | cons z zs ih =>
    simp only [countdowns, card_prependMasks, card_union_add_card_inter, split_words, ih,
      halfWords]

def maskSize : List Bool → ℕ
  | [] => 0
  | false :: w => maskSize w
  | true :: w => maskSize w + 1

private def shortMasks : ℕ → ℕ → Finset (List Bool)
  | _, 0 => ∅
  | 0, _ + 1 => {[]}
  | h + 1, d + 1 => prependMasks (shortMasks h (d + 1)) (shortMasks h d)

private theorem card_shortMasks (h d : ℕ) : (shortMasks h d).card = smallSets h d := by
  induction h generalizing d with
  | zero => cases d <;> simp [shortMasks, smallSets]
  | succ h ih =>
    cases d with
    | zero => simp [shortMasks, smallSets]
    | succ d => rw [shortMasks, card_prependMasks, smallSets, ih, ih]

private theorem countdown_short (zs : List ((X → Bool) → Bool)) (S : Finset (X → Bool))
    (w : List Bool) (d : ℕ) (hw : w ∈ countdowns zs S) (hs : maskSize w < d) :
    w ∈ shortMasks zs.length d := by
  induction zs generalizing S w d with
  | nil =>
    rw [countdowns] at hw
    split at hw
    · exact False.elim (notMem_empty _ hw)
    cases d with
    | zero => omega
    | succ d => exact hw
  | cons z zs ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [List.length_cons, shortMasks, prependMasks]
      cases w with
      | nil => simp [countdowns, prependMasks] at hw
      | cons b w =>
        cases b with
        | false =>
          refine mem_union_left _ (mem_image.2 ⟨w, ?_, rfl⟩)
          rcases (countdown_skip z zs S w).1 hw with h | h <;> exact ih _ w _ h hs
        | true =>
          refine mem_union_right _ (mem_image.2 ⟨w, ?_, rfl⟩)
          exact ih _ w _ ((countdown_split z zs S w).1 hw).1 (Nat.lt_of_succ_lt_succ hs)

/-- For a trace of a program, order the gates from earliest to latest.
A mask of size at least d gives a binary countdown in that order. -/
theorem Trace.countdown {zs : List ((X → Bool) → Bool)} {S : Finset (X → Bool)}
    (ht : Trace zs S) {d : ℕ} (h : smallSets zs.length d < S.card) :
    ∃ w ∈ countdowns zs.reverse S, d ≤ maskSize w := by
  have hinj : Set.InjOn (notVal zs.reverse) (S : Set (X → Bool)) := by
    intro x hx y hy he
    apply ht.2 x hx y hy
    exact eq_notVal_of_agree (fun z hz => agree_of_value zs.reverse x y he z
      (List.mem_reverse.2 hz))
  have hc : (countdowns zs.reverse S).card = S.card := by
    rw [card_countdowns, card_image_of_injOn hinj]
  by_contra hn
  have hsub : countdowns zs.reverse S ⊆ shortMasks zs.reverse.length d := by
    intro w hw
    exact countdown_short _ _ _ _ hw (lt_of_not_ge (fun hd => hn ⟨w, hw, hd⟩))
  have hle := card_le_card hsub
  rw [hc, card_shortMasks, List.length_reverse] at hle
  exact h.not_ge hle

end NotTrace

end MonoCircuit
