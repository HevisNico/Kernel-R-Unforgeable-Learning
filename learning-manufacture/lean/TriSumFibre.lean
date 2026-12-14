module

public import TriSumHost

/-! Conditioning on a specific Tri-Sum-And row. The pivot slot is
overwritten, leaving its former seed bit as an unused coin. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.TriSum
open scoped BigOperators
open Function

variable {m n : ℕ}
abbrev Seed (n : ℕ) := Fin n → Bool

def free (π : Pin n) (i : Fin n) :=
  ∀ b, π ≠ some (i,b)

theorem read_free {π : Pin n} {i : Fin n} (h : free π i) (x : Seed n) :
    applyPin π x i = x i := by
  cases π with
  | none => rfl
  | some pb =>
    obtain ⟨p,b⟩ := pb
    have ne : i ≠ p := fun e => h b (by rw [e])
    exact update_of_ne ne _ _

theorem commute_pin {π : Pin n} {i : Fin n} (h : free π i) (x : Seed n) (b : Bool) :
    applyPin π (update x i b) = update (applyPin π x) i b := by
  cases π with
  | none => rfl
  | some pb =>
    obtain ⟨p,c⟩ := pb
    have ne : i ≠ p := fun e => h c (by rw [e])
    exact update_comm ne _ _ _

def offset (H : Host n m) (π : Pin n) (j : Fin m) (x : Seed n) :=
  let y := applyPin π x
  Masks.tri false (y (H j 1)) (y (H j 2)) (y (H j 3)) (y (H j 4))

def force (H : Host n m) (π : Pin n) (j : Fin m) (x : Seed n) (a : Bool) :=
  update x (H j 0) (a ^^ offset H π j x)

variable (H : Host n m) (π : Pin n) (j : Fin m)

theorem first_xor (h : free π (H j 0)) (x : Seed n) :
    generator H π x j = (x (H j 0) ^^ offset H π j x) := by
  simp only [generator,eval,read_free h,offset,Masks.tri,Bool.false_xor,Bool.xor_assoc]

theorem offset_force (h : free π (H j 0)) (x : Seed n) (a : Bool) :
    offset H π j (force H π j x a) = offset H π j x := by
  have ne (k : Fin 5) (hk : k ≠ 0) : H j k ≠ H j 0 := (H j).injective.ne hk
  simp only [offset,force,commute_pin h, update_of_ne (ne 1 (by decide)),
    update_of_ne (ne 2 (by decide)), update_of_ne (ne 3 (by decide)),update_of_ne (ne 4 (by decide))]

theorem forced_value (h : free π (H j 0)) (x : Seed n) (a : Bool) :
    generator H π (force H π j x a) j = a := by
  rw [first_xor _ _ _ h,offset_force _ _ _ h]
  simp [force]

def exchange (h : free π (H j 0)) : Equiv.Perm (Seed n × Bool) :=
  Involutive.toPerm (fun w => (force H π j w.1 w.2,generator H π w.1 j)) (by
    rintro ⟨x,a⟩
    refine Prod.ext ?_ (forced_value _ _ _ h x a)
    change force H π j (force H π j x a) (generator H π x j) = x
    unfold force
    rw [first_xor _ _ _ h]
    have e := offset_force H π j h x a
    unfold force at e
    rw [e]
    simp)

def conditional (a : Bool) (U : Seed m → Bool) :=
  𝔼 x, bit (U (generator H π (force H π j x a)))

theorem split_law (h : free π (H j 0)) (U : Seed m → Bool) :
    law (generator H π) U = 𝔼 b, conditional H π j b (fun y => U (put j b y)) := by
  have eq := Fintype.expect_equiv (exchange H π j h)
    (fun w => bit (U (put j w.2 (generator H π (force H π j w.1 w.2)))))
    (fun w => bit (U (generator H π w.1))) (by
      rintro ⟨x,b⟩
      change bit (U (update _ j b)) = bit (U (generator H π (force H π j x b)))
      have e := forced_value H π j h x b
      have he : update (generator H π (force H π j x b)) j b = generator H π (force H π j x b) := by
        exact (congrArg (update (generator H π (force H π j x b)) j) e.symm).trans (update_eq_self _ _)
      rw [he])
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_product] at eq
  unfold conditional law
  rw [Finset.expect_comm]
  simpa only [Fintype.expect_const] using eq.symm


def coord (i : Fin m) (x : Seed m) := x i

theorem closed (a : Bool) (i : Fin m) :
    Poly coord 1 (fun y => coord i (put j a y)) := by
  by_cases e : i = j
  · subst i
    simp only [coord,put,update_self]
    exact .weaken (by decide : 0 ≤ 1) (.const a)
  · simp only [coord,put,update_of_ne e]
    exact .coord i

variable {X D : Type} [Fintype X] [Nonempty X]

/-- Mask permutations may depend on the input. After the coins have been
fixed, visible rows must have degree at most one outside the failure event.
The hidden row itself need not have low degree. -/
def projects (v : D → X → Bool) (f : X → Bool) (e : X → Equiv.Perm (Seed n))
    (bad : Seed n → Bool) :=
  ∀ s, bad s = false → ∀ i, i ≠ j →
    Poly v 1 (fun x => generator H π (force H π j (e x s) (f x)) i)

theorem conditional_gap (v : D → X → Bool) (f : X → Bool) (hf : Balanced f)
    (e : X → Equiv.Perm (Seed n)) (bad : Seed n → Bool)
    (proj : projects H π j v f e bad) {ε : ℝ} (hε : 0 ≤ ε) {d : ℕ}
    (corr : ∀ P, Poly v d P → |𝔼 x, phase (f x) (P x)| ≤ ε)
    (T : Seed m → Bool) (ht : Poly coord d T) (a b : Bool) :
    |conditional H π j a (T ∘ put j a) - conditional H π j b (T ∘ put j a)| ≤
      ε + 𝔼 s, bit (bad s) := by
  let V := fun s x => put j a (generator H π (force H π j (e x s) (f x)))
  let p := fun t => conditional H π j t (T ∘ put j a)
  have sample : ∀ x, (𝔼 s, bit (T (V s x))) = p (f x) :=
    fun x => Fintype.expect_equiv (e x) _ _ (fun _ => rfl)
  have lit : ∀ s, bad s = false → ∀ i, Poly v 1 (fun x => coord i (V s x)) := by
    intro s hs i
    by_cases h : i = j
    · subst i
      simp only [coord,V,put,update_self]
      exact .weaken (by decide : 0 ≤ 1) (.const a)
    · simp only [coord,V,put,update_of_ne h]
      exact proj s hs i h
  have g := projected_gap f hf V T p sample bad hε coord v ht lit corr
  change |p a - p b| ≤ _
  have nn := (abs_nonneg _).trans g
  cases a <;> cases b
  · simpa only [sub_self,abs_zero] using nn
  · rw [abs_sub_comm]; exact g
  · exact g
  · simpa only [sub_self,abs_zero] using nn

/-- Finite Tri-Sum-And reduction for arbitrary support. The conditional
laws and their decomposition are derived from the host, without a
probabilistic hypothesis on the root row. -/
theorem finite_bound {r d : ℕ} (clear : Clear H r) (B : Finset (Fin m)) (hb : B.card ≤ r)
    (rows : List (Fin m)) (cover : ∀ i, i ∈ B ∨ i ∈ rows)
    (unfixed : ∀ i ∈ rows, free π (H i 0))
    (v : D → X → Bool) (f : X → Bool) (hf : Balanced f)
    (e : Fin m → X → Equiv.Perm (Seed n)) (bad : Fin m → Seed n → Bool)
    (proj : ∀ i ∈ rows, projects H π i v f (e i) (bad i))
    {ε : ℝ} (hε : 0 ≤ ε)
    (corr : ∀ P, Poly v d P → |𝔼 x, phase (f x) (P x)| ≤ ε)
    (T : Seed m → Bool) (ht : Poly coord d T) :
    |law (generator H π) T - uniform T| ≤
      (rows.map fun i => ε + 𝔼 s, bit (bad i s)).sum :=
  generator_bound _ B (peelable clear π B hb) rows cover coord d _
    (fun i _ => closed i) (conditional H π)
    (fun i hi => split_law H π i (unfixed i hi))
    (fun i hi U hu => conditional_gap H π i v f hf (e i) (bad i) (proj i hi)
      hε corr U hu) T ht

end GrowingDegree.TriSum
