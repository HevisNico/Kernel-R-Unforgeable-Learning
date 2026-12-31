import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Exact attribution at the time of delivery

The observable state can contain a complete history. The user of a body is a separate
role in the role-blind example. No distribution or bound on verifier memory is required.
The score result takes the interval premises from the analytic circulation note as inputs.
-/

namespace Beneficiary

variable {S Q R V : Type}

/-- An observable rule can meet both obligations iff no required and forbidden
deliveries have the same view. The reverse implication constructs the largest safe rule. -/
theorem separation (view : S → V) (required forbidden : S → Prop) :
    (∃ grant : V → Prop, (∀ s, required s → grant (view s)) ∧
      (∀ s, forbidden s → ¬ grant (view s))) ↔
    (∀ s t, required s → forbidden t → view s ≠ view t) := by
  constructor
  · rintro ⟨grant, yes, no⟩ s t hs ht eq
    exact no t ht (eq ▸ yes s hs)
  · intro separated
    refine ⟨fun v => ∀ t, forbidden t → v ≠ view t, ?_, ?_⟩
    · exact fun s hs t ht => separated s t hs ht
    · exact fun t ht safe => safe t ht rfl

/-- State includes the initial obligation and the possible outcomes of immediate
delivery. A probe may change the state, including consuming a physical reading. -/
structure Experiment (S Q R : Type) where
  required : S → Prop
  forbidden : S → Prop
  step : S → Q → R → S → Prop

def update (g : Experiment S Q R) (b : S → Prop) (q : Q) (r : R) (t : S) : Prop :=
  ∃ s, b s ∧ g.step s q r t

/-- A well-founded tree of justified decisions, indexed by the possible current states.
Empty reply branches need no special case. There is no uniform depth parameter. -/
inductive CanDecide (g : Experiment S Q R) : (S → Prop) → Prop where
  | serve {b : S → Prop} (safe : ∀ s, b s → ¬ g.forbidden s) : CanDecide g b
  | refuse {b : S → Prop} (free : ∀ s, b s → ¬ g.required s) : CanDecide g b
  | ask {b : S → Prop} (q : Q) (branches : ∀ r, CanDecide g (update g b q r)) :
      CanDecide g b

/-- A family of unresolved sets that has at least one unresolved continuation
for each probe. The family need not be finite. -/
structure Obstruction (g : Experiment S Q R) (family : (S → Prop) → Prop) : Prop where
  need : ∀ b, family b → ∃ s, b s ∧ g.required s
  ban : ∀ b, family b → ∃ s, b s ∧ g.forbidden s
  persists : ∀ b, family b → ∀ q, ∃ r, family (update g b q r)

theorem excludes {g : Experiment S Q R} {family : (S → Prop) → Prop}
    (obs : Obstruction g family) {b : S → Prop} (tree : CanDecide g b) :
    ¬ family b := by
  induction tree with
  | serve safe =>
    intro h
    obtain ⟨s, hs, hb⟩ := obs.ban _ h
    exact safe s hs hb
  | refuse free =>
    intro h
    obtain ⟨s, hs, hn⟩ := obs.need _ h
    exact free s hs hn
  | ask q _ ih =>
    intro h
    obtain ⟨r, hr⟩ := obs.persists _ h q
    exact ih r hr

/-- Exact duality. If there is no decision tree, all sets without a tree form
an obstruction. This uses classical logic in the forward implication. -/
theorem noDecision_iff (g : Experiment S Q R) (b : S → Prop) :
    (¬ CanDecide g b) ↔ ∃ family, Obstruction g family ∧ family b := by
  constructor
  · intro hn
    refine ⟨fun a => ¬ CanDecide g a, ?_, hn⟩
    constructor
    · intro a ha
      apply Classical.byContradiction
      intro absent
      exact ha (.refuse (fun s hs h => absent ⟨s, hs, h⟩))
    · intro a ha
      apply Classical.byContradiction
      intro absent
      exact ha (.serve (fun s hs h => absent ⟨s, hs, h⟩))
    · intro a ha q
      apply Classical.byContradiction
      intro absent
      apply ha
      apply CanDecide.ask q
      intro r
      exact Classical.byContradiction (fun h => absent ⟨r, h⟩)
  · rintro ⟨family, obs, hb⟩ tree
    exact excludes obs tree hb

/-- The beneficiary is fixed in each run, but does not occur in the physical law.
The Boolean records whether that beneficiary experienced the first event. -/
def blind (law : S → Q → R → S → Prop) : Experiment (S × Bool) Q R where
  required x := x.2 = true
  forbidden x := x.2 = false
  step x q r y := law x.1 q r y.1 ∧ y.2 = x.2

/-- Even a single initial physical state admits no exact personal decision if
both assignments of the role are allowed and the entire interface ignores it. -/
theorem noPersonalDecision (law : S → Q → R → S → Prop)
    (total : ∀ s q, ∃ r t, law s q r t) (start : S) :
    ¬ CanDecide (blind law) (fun x => x.1 = start) := by
  let paired : ((S × Bool) → Prop) → Prop :=
    fun a => ∃ s, a (s, true) ∧ a (s, false)
  apply (noDecision_iff _ _).mpr
  refine ⟨paired, ?_, start, rfl, rfl⟩
  constructor
  · rintro a ⟨s, h, _⟩
    exact ⟨(s, true), h, rfl⟩
  · rintro a ⟨s, _, h⟩
    exact ⟨(s, false), h, rfl⟩
  · rintro a ⟨s, ht, hf⟩ q
    obtain ⟨r, t, h⟩ := total s q
    exact ⟨r, t, ⟨(s, true), ht, h, rfl⟩, ⟨(s, false), hf, h, rfl⟩⟩

/-- Sharp tolerance of the open score envelopes for a correct word. The score is
the signed measurement after adding at most e in absolute error. This theorem
does not assert that every envelope endpoint is physically attainable. -/
theorem scoreTolerance (e : ℝ) :
    (∃ grant : ℝ → Prop,
      (∀ z : ℝ, 341/384 - 177/500 - e < z → grant z) ∧
      (∀ z : ℝ, z < 177/500 + e → ¬ grant z)) ↔ e ≤ 8641/96000 := by
  constructor
  · rintro ⟨grant, yes, no⟩
    by_contra h
    have pos : 8641/96000 < e := lt_of_not_ge h
    exact no (341/768) (by linarith) (yes (341/768) (by linarith))
  · intro h
    refine ⟨fun z => 341/768 < z, ?_, ?_⟩
    · intro z hz
      linarith
    · intro z hz
      exact not_lt_of_ge (show z ≤ 341/768 by linarith)

/-- Interface to the cell timing and fluid inequalities, on the visits of ONE run.
The last assumption is the consequence of the central gain increase for any one
of the mandatory voting cells. We make all physical premises explicit. -/
structure Visits (I : Type) (e : ℝ) where
  clean : I → Prop
  original : I → Prop
  matchesWord : I → Prop
  votes : I → Prop
  score : I → ℝ
  ready : ∀ i, clean i → original i → matchesWord i → votes i
  word : ∀ i, votes i → matchesWord i
  high : ∀ i, matchesWord i → original i → 341/384 - 177/500 - e < score i
  low : ∀ i, matchesWord i → ¬ original i → score i < 177/500 + e
  consumed : ∀ i j, votes i → votes j → i = j

def acts {I : Type} {e : ℝ} (v : Visits I e) (cut : ℝ) (i : I) : Prop :=
  v.votes i ∧ cut < v.score i

/-- Clean service, soundness for every visit, and uniqueness in one run.
Only the recipient body is identified. -/
theorem localDelivery {I : Type} {e : ℝ} (v : Visits I e) (cut : ℝ)
    (lo : 177/500 + e ≤ cut) (hi : cut ≤ 341/384 - 177/500 - e) :
    (∀ i, v.clean i → v.original i → v.matchesWord i → acts v cut i) ∧
    (∀ i, acts v cut i → v.original i ∧ v.matchesWord i) ∧
    (∀ i j, acts v cut i → acts v cut j → i = j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i clean body word
    exact ⟨v.ready i clean body word, lt_of_le_of_lt hi (v.high i word body)⟩
  · intro i action
    have word := v.word i action.1
    refine ⟨?_, word⟩
    by_contra other
    exact (not_lt_of_ge lo) (lt_trans action.2 (v.low i word other))
  · intro i j left right
    exact v.consumed i j left.1 right.1

/-! ## Authorization and receipt are separate obligations

The history runs through delivery. The choice is made from the last available
view. Each history specifies the consequences of the possible final actions.
Several people can receive the same result. -/

variable {H A P : Type}

structure Service (H A P : Type) where
  witnessed : H → P → Prop
  owed : H → P → Prop
  authorized : H → A → P → Prop
  receives : H → A → P → Prop

def suitable (d : Service H A P) (h : H) (a : A) : Prop :=
  (∀ p, d.owed h p → d.authorized h a p ∧ d.receives h a p) ∧
  (∀ p, d.authorized h a p ∨ d.receives h a p → d.witnessed h p)

def delivers (d : Service H A P) (view : H → V) (policy : V → A) : Prop :=
  ∀ h, suitable d h (policy (view h))

/-- One common final action is needed on each entire observation class. -/
theorem delivery_iff (d : Service H A P) (view : H → V) :
    (∃ policy, delivers d view policy) ↔
      ∀ v, ∃ a, ∀ h, view h = v → suitable d h a := by
  constructor
  · rintro ⟨policy, correct⟩ v
    refine ⟨policy v, ?_⟩
    intro h eq
    rw [← eq]
    exact correct h
  · intro common
    refine ⟨fun v => Classical.choose (common v), ?_⟩
    intro h
    exact Classical.choose_spec (common (view h)) h rfl

/-- At one view, at most one history per action suffices to witness infeasibility.
The function may return the same history for multiple actions. -/
theorem noDelivery_iff (d : Service H A P) (view : H → V) :
    (¬ ∃ policy, delivers d view policy) ↔
      ∃ v, ∃ bad : A → H, ∀ a, view (bad a) = v ∧ ¬ suitable d (bad a) a := by
  constructor
  · intro impossible
    apply Classical.byContradiction
    intro noBad
    apply impossible
    apply (delivery_iff d view).mpr
    intro v
    apply Classical.byContradiction
    intro noAction
    have failure : ∀ a, ∃ h, view h = v ∧ ¬ suitable d h a := by
      intro a
      apply Classical.byContradiction
      intro noneBad
      apply noAction
      refine ⟨a, ?_⟩
      intro h eq
      exact Classical.byContradiction (fun hn => noneBad ⟨h, eq, hn⟩)
    exact noBad ⟨v, fun a => Classical.choose (failure a),
      fun a => Classical.choose_spec (failure a)⟩
  · rintro ⟨v, bad, hbad⟩ possible
    obtain ⟨a, ok⟩ := (delivery_iff d view).mp possible v
    exact (hbad a).2 (ok (bad a) (hbad a).1)

/-- The witness may remain the sole operator. Even joint receipt by one absent
person suffices. The continuation may depend on the chosen final action. -/
theorem sharedReceipt (d : Service H A P) (view : H → V) (h : H) (p : P)
    (due : d.owed h p)
    (share : ∀ a, d.receives h a p →
      ∃ t q, view t = view h ∧ ¬ d.witnessed t q ∧ d.receives t a q) :
    ¬ ∃ policy, delivers d view policy := by
  intro possible
  obtain ⟨a, ok⟩ := (delivery_iff d view).mp possible (view h)
  obtain ⟨t, q, eq, absent, received⟩ := share a ((ok h rfl).1 p due).2
  exact absent ((ok t eq).2 q (.inr received))

/-- The witness (true) alone is authorized. The second history coordinate
records whether the usable result is also shared. The output itself is the
whole service in this model. -/
def exportService (clean : S → Prop) (release : S → A → Prop) :
    Service (S × Bool) A Bool where
  witnessed _ p := p = true
  owed h p := clean h.1 ∧ p = true
  authorized h a p := release h.1 a ∧ p = true
  receives h a p := release h.1 a ∧ (p = true ∨ h.2 = true)

/-- The complete physical record may be observed and the witness may stay
in control. No exclusivity of receipt follows for a freely shared result. -/
theorem noExclusiveExport (clean : S → Prop) (release : S → A → Prop)
    (record : S → V) (s : S) (hs : clean s) :
    ¬ ∃ policy, delivers (exportService clean release) (fun h => record h.1) policy := by
  apply sharedReceipt (exportService clean release) (fun h => record h.1)
    (s, false) true ⟨hs, rfl⟩
  intro a received
  exact ⟨(s, true), false, rfl, (by decide : false ≠ true), received.1, Or.inr rfl⟩

end Beneficiary
