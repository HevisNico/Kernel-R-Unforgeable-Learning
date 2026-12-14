module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.Group
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi

/-! Section 9. Two chains over an arbitrary group. The residual coordinates
are retained to give a bijection on all six fresh variables per step. -/
@[expose] public section
namespace GrowingDegree.Chains
variable {G : Type*} [Group G]

abbrev Seed (G : Type*) := G × G × G × G × G × G
abbrev Rows (G : Type*) := G × G × G × G
abbrev Block (G : Type*) := Rows G × G × G

def step (x y : G) : Seed G ≃ Block G where
  toFun
    | (u,v,p,q,s,t) => ((x*p*q, u*p*q, s*t*v, s*t*y),p,s)
  invFun
    | ((a,b,c,d),p,s) => (b*a⁻¹*x,y*d⁻¹*c,p,p⁻¹*x⁻¹*a,s,s⁻¹*d*y⁻¹)
  left_inv := by
    rintro ⟨u,v,p,q,s,t⟩
    simp only [Prod.mk.injEq]
    repeat' first | constructor | group
  right_inv := by
    rintro ⟨⟨a,b,c,d⟩,p,s⟩
    simp only [Prod.mk.injEq]
    repeat' first | constructor | group

def encode : (n : ℕ) → G → G → (Fin n → Seed G) → Fin n → Block G
  | 0, _, _, _ => Fin.elim0
  | n+1, x, y, z => Fin.cons (step x y (z 0))
      (encode n (z 0).1 (z 0).2.1 (Fin.tail z))

def decode : (n : ℕ) → G → G → (Fin n → Block G) → Fin n → Seed G
  | 0, _, _, _ => Fin.elim0
  | n+1, x, y, w =>
    let z := (step x y).symm (w 0)
    Fin.cons z (decode n z.1 z.2.1 (Fin.tail w))

/-- Uniform fresh variables give independent uniform chain rows and two
independent residual letters at every step. -/
def chainEquiv (n : ℕ) (x y : G) : (Fin n → Seed G) ≃ (Fin n → Block G) where
  toFun := encode n x y
  invFun := decode n x y
  left_inv := by
    intro z
    induction n generalizing x y with
    | zero => exact Subsingleton.elim _ _
    | succ n ih =>
      simp only [encode, decode, Fin.cons_zero, Fin.tail_cons, Equiv.symm_apply_apply,
        ih, Fin.cons_self_tail]
  right_inv := by
    intro w
    induction n generalizing x y with
    | zero => exact Subsingleton.elim _ _
    | succ n ih =>
      simp only [encode, decode, Fin.cons_zero, Fin.tail_cons, Equiv.apply_symm_apply,
        ih, Fin.cons_self_tail]

def central : (n : ℕ) → G → G → G → (Fin n → Seed G) → G
  | 0, x, y, z, _ => x*z*y
  | n+1, _, _, z, v => central n (v 0).1 (v 0).2.1 z (Fin.tail v)

def word : (n : ℕ) → (Fin n → Rows G) → G → G
  | 0, _, e => e
  | n+1, w, e =>
    let (a,b,c,d) := w 0
    a*b⁻¹ * word n (Fin.tail w) e * (c⁻¹*d)

def rows (n : ℕ) (x y : G) (v : Fin n → Seed G) : Fin n → Rows G :=
  fun i => (encode n x y v i).1

theorem telescope (n : ℕ) (x y z : G) (v : Fin n → Seed G) :
    word n (rows n x y v) (central n x y z v) = x*z*y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [word, central]
    have tail : Fin.tail (rows (n+1) x y v) =
        rows n (v 0).1 (v 0).2.1 (Fin.tail v) := by
      funext i
      simp [Fin.tail, rows, encode]
    rw [tail, ih]
    simp only [rows, encode, Fin.cons_zero, step, Equiv.coe_fn_mk]
    group

def output (n : ℕ) (z : G) (v : Fin n → Seed G) : (Fin n → Rows G) × G :=
  (rows n z z v, central n z z z v)

theorem recover (n : ℕ) (z : G) (v : Fin n → Seed G) :
    word n (output n z v).1 (output n z v).2 = z^3 := by
  change word n (rows n z z v) (central n z z z v) = _
  rw [telescope]
  simp [pow_succ]


theorem unique_center (n : ℕ) (w : Fin n → Rows G) :
    Function.Injective (word n w) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih =>
    intro a b h
    simp only [word] at h
    exact ih _ (mul_left_cancel (mul_right_cancel h))

abbrev Fibre (n : ℕ) (g : G) :=
  {w : (Fin n → Rows G) × G // word n w.1 w.2 = g}

/-- Exact sampling of the product fibre, including the multiplicity of each
output. No commutation of adjacent letters is used. -/
def fibreEquiv (n : ℕ) (z : G) :
    (Fin n → Seed G) ≃ Fibre n (z^3) × (Fin n → G × G) where
  toFun v := (⟨output n z v, recover n z v⟩, fun i => (encode n z z v i).2)
  invFun u := (chainEquiv n z z).symm (fun i => (u.1.val.1 i, u.2 i))
  left_inv v := (chainEquiv n z z).symm_apply_apply v
  right_inv := by
    rintro ⟨⟨⟨w,e⟩,hw⟩,r⟩
    let v := (chainEquiv n z z).symm (fun i => (w i,r i))
    have h : encode n z z v = (fun i => (w i,r i)) :=
      (chainEquiv n z z).apply_symm_apply _
    have hr : rows n z z v = w := by unfold rows; rw [h]
    have he := recover n z v
    change word n (rows n z z v) (central n z z z v) = z^3 at he
    rw [hr] at he
    apply Prod.ext
    · apply Subtype.ext
      exact Prod.ext hr (unique_center n w (he.trans hw.symm))
    · change (fun i => (encode n z z v i).2) = r
      rw [h]

/-- Every completion by ternary rows still has the same collision criterion.
The extra seed is independent of the six letters at each chain step. -/
theorem disjoint_iff {J K : Type*} (n : ℕ)
    (extra : G → (Fin n → Seed G) → (J → G) → K → G)
    (constant : ∀ g k, extra g (fun _ => (g,g,g,g,g,g)) (fun _ => g) k = g^3)
    (a b : G) :
    (∀ v u s t, (output n a v, extra a v s) ≠ (output n b u, extra b u t)) ↔
      a^3 ≠ b^3 := by
  constructor
  · intro dis eq
    let all := fun g : G => fun _ : Fin n => (g,g,g,g,g,g)
    have hrows : ∀ g, rows n g g (all g) = fun _ => (g^3,g^3,g^3,g^3) := by
      intro g
      unfold all
      clear dis constant extra all
      induction n with
      | zero => exact Subsingleton.elim _ _
      | succ n ih =>
        funext i
        cases i using Fin.cases with
        | zero => simp [rows, encode, step, pow_succ]
        | succ i =>
          simp only [rows, encode, Fin.cons_succ]
          exact congrFun ih i
    apply dis (all a) (all b) (fun _ => a) (fun _ => b)
    have hr : rows n a a (all a) = rows n b b (all b) := by rw [hrows, hrows b, eq]
    apply Prod.ext
    · apply Prod.ext hr
      have ha := recover n a (all a)
      have hb := recover n b (all b)
      unfold output at ha hb
      simp only [hr, eq] at ha
      exact unique_center n _ (ha.trans hb.symm)
    · funext k
      exact (constant a k).trans (eq.trans (constant b k).symm)
  · intro ne v u s t same
    apply ne
    rw [← recover n a v, ← recover n b u, Prod.mk.inj same |>.1]

end GrowingDegree.Chains


namespace GrowingDegree.GroupMasks
variable {G : Type*} [Group G]

/-- §6.2. The two interior masks parameterise the whole root fibre. -/
def root (a b c : G) : G × G ≃ {w : G × G × G // w.1 * w.2.1 * w.2.2 = a*b*c} where
  toFun
    | (r,s) => ⟨(a*r,r⁻¹*b*s,s⁻¹*c), by dsimp; group⟩
  invFun w := (a⁻¹*w.val.1,c*w.val.2.2⁻¹)
  left_inv := by
    rintro ⟨r,s⟩
    simp
  right_inv := by
    rintro ⟨⟨x,y,z⟩,h⟩
    change x*y*z = a*b*c at h
    apply Subtype.ext
    simp only [Prod.mk.injEq]
    refine ⟨by group,?_,by group⟩
    calc
      _ = x⁻¹ * (a*b*c) * z⁻¹ := by group
      _ = y := by rw [← h]; group

/-- Fresh masks with a fixed left parent (outgoing mask r). -/
def left (b c r : G) : G × G ≃ G × G where
  toFun
    | (s,t) => (r⁻¹*b*s,s⁻¹*c*t)
  invFun
    | (y,z) => (b⁻¹*r*y,c⁻¹*(b⁻¹*r*y)*z)
  left_inv := by rintro ⟨s,t⟩; exact Prod.ext (by dsimp; group) (by dsimp; group)
  right_inv := by rintro ⟨y,z⟩; exact Prod.ext (by dsimp; group) (by dsimp; group)

/-- A fixed middle parent has incoming and outgoing masks l and r. -/
def middle (a c l r : G) : G × G ≃ G × G where
  toFun
    | (s,t) => (s*a*l⁻¹,r⁻¹*c*t)
  invFun
    | (x,z) => (x*l*a⁻¹,c⁻¹*r*z)
  left_inv := by rintro ⟨s,t⟩; exact Prod.ext (by dsimp; group) (by dsimp; group)
  right_inv := by rintro ⟨x,z⟩; exact Prod.ext (by dsimp; group) (by dsimp; group)

/-- Fresh masks with a fixed right parent (incoming mask l). -/
def right (a b l : G) : G × G ≃ G × G where
  toFun
    | (s,t) => (t*a*s⁻¹,s*b*l⁻¹)
  invFun
    | (x,y) => (y*l*b⁻¹,x*(y*l*b⁻¹)*a⁻¹)
  left_inv := by rintro ⟨s,t⟩; exact Prod.ext (by dsimp; group) (by dsimp; group)
  right_inv := by rintro ⟨x,y⟩; exact Prod.ext (by dsimp; group) (by dsimp; group)

theorem hidden (a b c l r s t : G) (h : a*b*c = 1) :
    (l*a*r) * (r⁻¹*b*s) * (s⁻¹*c*t) = l*t := by
  calc
    _ = l * (a*b*c) * t := by group
    _ = _ := by rw [h,mul_one]

theorem rotate (a b c : G) (h : b*c = a⁻¹) : b*c*a = 1 ∧ c*a*b = 1 := by
  have hc : c = b⁻¹*a⁻¹ := by rw [← h, inv_mul_cancel_left]
  rw [hc]
  constructor <;> group

end GrowingDegree.GroupMasks
