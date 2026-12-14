module

public import AccessModel
public import TripleLengths

/-! Integer expressions for direct row access. The derived atoms use
at most a logarithmic number of multiplications on integers of at most
quadratic logarithmic width. Each read is charged the cube of that
width budget, including the derivation. -/
@[expose] public section
namespace GrowingDegree.Triple.Access
open Cover.Access (Op op_bound width)
open Family

structure Input where
  q : ℕ
  row : Fin (4*q)
  slot : Fin 3

def budget (q : ℕ) := (2*Nat.log 2 q + 8)^2

inductive Atom
  | row | slot | length | two | three | inversePower | small (i : Fin 6)

def Atom.read (x : Input) : Atom → ℤ
  | .row => x.row.val
  | .slot => x.slot.val
  | .length => x.q
  | .two => ↑(2^scale x.q : ℕ)
  | .three => ↑(3^scale x.q : ℕ)
  | .inversePower => ↑(((3^count x.q+1)/2)^count x.q : ℕ)
  | .small i => i.val

inductive Expr
  | get (a : Atom)
  | run (op : Op) (l r : Expr)

def Expr.eval (x : Input) : Expr → ℤ
  | .get a => a.read x
  | .run op l r => op.run (l.eval x) (r.eval x)

def Expr.cost (x : Input) : Expr → ℕ
  | .get _ => (budget x.q)^3
  | .run _ l r => l.cost x + r.cost x +
      (width (l.eval x).natAbs + width (r.eval x).natAbs)^2


theorem atom_bound (x : Input) (a : Atom) : (a.read x).natAbs < 2^budget x.q := by
  let k := Nat.log 2 x.q
  have g : 4*x.q < 2^budget x.q := by
    have e := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x.q
    have h : k+1+2 ≤ budget x.q := by unfold budget k; nlinarith
    refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide) h)
    unfold k
    rw [pow_add _ _ 2]
    omega
  have p := x.row.isLt
  have b : 5 < 2^budget x.q := by
    refine lt_of_lt_of_le (by decide : 5 < 2^3) (Nat.pow_le_pow_right (by decide) ?_)
    unfold budget
    exact le_trans (by decide : 3 ≤ 8^2) (Nat.pow_le_pow_left (by omega) _)
  have ck : count x.q ≤ k := by unfold count scale k; omega
  have sk : scale x.q ≤ count x.q := by unfold count; omega
  have u : 3^count x.q ≤ 2^(2*k) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) _).trans
      (Nat.pow_le_pow_right (by decide) ck)
  have f : 2*k < budget x.q := by unfold budget k; nlinarith
  have v := u.trans_lt (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) f)
  have w := (Nat.pow_le_pow_right (by decide : 0 < 3) sk).trans_lt v
  have z := (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _).trans_lt w
  have r : ((3^count x.q+1)/2)^count x.q < 2^budget x.q := by
    have one := one_le_pow₀ (n := count x.q) (by decide : 1 ≤ (3:ℕ))
    refine (Nat.pow_le_pow_left (by omega : (3^count x.q+1)/2 ≤ 2^(2*k)) _).trans_lt ?_
    rw [← pow_mul]
    apply pow_lt_pow_right₀ (by decide)
    have h := Nat.mul_le_mul_left (2*k) ck
    change 2*k*count x.q < (2*k+8)^2
    nlinarith
  cases a <;> simp only [Atom.read,Int.natAbs_natCast] <;> omega

theorem Expr.bound (p : Expr) : ∃ c d : ℕ, ∀ x : Input,
    (p.eval x).natAbs < 2^(c*budget x.q) ∧ p.cost x ≤ d*(budget x.q)^3 := by
  induction p with
  | get a => exact ⟨1,1,fun x => by simpa [eval,cost] using atom_bound x a⟩
  | run op l r ih il =>
    obtain ⟨a,b,h⟩ := ih
    obtain ⟨c,d,g⟩ := il
    refine ⟨a+c+1,b+d+(a+c+4)^2,fun x => ?_⟩
    obtain ⟨u,v⟩ := h x
    obtain ⟨y,z⟩ := g x
    have w : 2 ≤ budget x.q := by unfold budget; exact le_trans (by decide : 2 ≤ 8^2) (Nat.pow_le_pow_left (by omega) _)
    constructor
    · refine (op_bound op u y).trans_le (Nat.pow_le_pow_right (by decide) ?_)
      rw [Nat.add_mul,Nat.add_mul,one_mul]; omega
    have aux (m k : ℕ) (e : m < 2^k) : width m ≤ k+2 := by
      by_cases hm : m = 0
      · simp [hm,width]
      exact Nat.add_le_add_right (Nat.log_lt_of_lt_pow hm e).le _
    have sum : width (l.eval x).natAbs + width (r.eval x).natAbs ≤ (a+c+4)*budget x.q := by
      rw [Nat.add_mul,Nat.add_mul]
      have := aux _ _ u
      have := aux _ _ y
      omega
    rw [cost,Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add v z) (by
      refine (Nat.pow_le_pow_left sum 2).trans ?_
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide)))

end GrowingDegree.Triple.Access
