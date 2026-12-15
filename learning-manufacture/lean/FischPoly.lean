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
  have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ', show m - 1 + 1 = m by omega]
  have h3 : 2 ^ 2 ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hσ : ∀ y, 2 ^ (m - 1) - 3 < weight ((padSubst p m).apply y) := by
    intro y
    have h1 := weight_padSubst m y
    omega
  let H := fun x : FischIn p m → Bool => polyFn p t fun e => x (.inl e)
  have hpar : ∀ x, weight x ≤ 2 ^ (m - 2 + 1) - 3 →
      (fischFn p t m x = true ↔ weight x % 2 = 0) := by
    rw [← hr]
    exact kardesFn_low _ H
  obtain ⟨l', hl', hlen, hmem⟩ := h.freezeAt (fun _ => true)
  obtain ⟨F', hF', hagree⟩ := hmem _ hF
  have heq : H ∘ (padSubst p m).apply = F' ∘ (padSubst p m).apply := by
    funext y
    simp only [Function.comp]
    have hx := (hσ y).le
    rw [hr] at hx
    have hfix := hg.high (hn.trans hr) (by omega) h hF hpar hx
    exact (kardesFn_high _ H _ (hσ y)).symm.trans (hagree _ hfix)
  have hc : HasMonoCircuit (H ∘ (padSubst p m).apply) l.length := by
    rw [heq]
    exact HasMonoCircuit.subst ⟨l', hl', hF', by omega⟩ _
  change HasMonoCircuit ((fun x : FischIn p m → Bool =>
    polyFn p t fun e => x (.inl e)) ∘ (padSubst p m).apply) l.length at hc
  rw [polyFn_padSubst] at hc
  exact poly_exp_sharp t _ _ ht hL htL hp1 hp2 hc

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

end MonoCircuit
