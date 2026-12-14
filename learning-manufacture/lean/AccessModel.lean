module

public import CoverIndex

/-! A bit-cost straight-line model. The only parameter derived from n
is the radix, obtained by dividing n by five, inspecting the binary
length, dividing the highest bit index by four and shifting one.
Charge its computation the square of the input width. Binary integer
operations are charged the square of the sum of operand widths. -/
@[expose] public section
namespace GrowingDegree.Cover.Access

structure Input where
  n : ℕ
  hn : 5 ≤ n
  row : Fin (2*n)
  slot : Fin 5

def width (n : ℕ) := Nat.log 2 n + 2
def radix (n : ℕ) := 2^bits n

inductive Op
  | plus | minus | times | quot | rem

def Op.run : Op → ℤ → ℤ → ℤ
  | .plus => (· + ·)
  | .minus => (· - ·)
  | .times => (· * ·)
  | .quot => (· / ·)
  | .rem => (· % ·)

inductive Atom
  | row | slot | base | small (i : Fin 6)

def Atom.read (x : Input) : Atom → ℤ
  | .row => x.row.val
  | .slot => x.slot.val
  | .base => radix x.n
  | .small i => i.val

inductive Expr
  | get (a : Atom)
  | run (op : Op) (l r : Expr)

def Expr.eval (x : Input) : Expr → ℤ
  | .get a => a.read x
  | .run op l r => op.run (l.eval x) (r.eval x)

def Expr.cost (x : Input) : Expr → ℕ
  | .get _ => (width x.n)^2
  | .run _ l r => l.cost x + r.cost x +
      (width (l.eval x).natAbs + width (r.eval x).natAbs)^2

theorem atom_bound (x : Input) (a : Atom) : (a.read x).natAbs < 2^width x.n := by
  have hn := x.hn
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x.n
  have g : 2*x.n < 2^width x.n := by
    rw [width,show Nat.log 2 x.n+2 = (Nat.log 2 x.n+1)+1 by rfl,pow_succ]
    omega
  have b : radix x.n ≤ x.n := by
    have e : bits x.n ≤ Nat.log 2 x.n :=
      (Nat.div_le_self _ 4).trans (Nat.log_mono_right (Nat.div_le_self _ _))
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) e).trans
      (Nat.pow_log_le_self _ (by omega))
  cases a <;> simp only [Atom.read,Int.natAbs_natCast] <;> omega

theorem op_bound (op : Op) {x y : ℤ} {a b : ℕ}
    (l : x.natAbs < 2^a) (r : y.natAbs < 2^b) :
    (op.run x y).natAbs < 2^(a+b+1) := by
  have h := one_le_pow₀ (n := b) (by decide : 1 ≤ (2:ℕ))
  have g := one_le_pow₀ (n := a) (by decide : 1 ≤ (2:ℕ))
  have u := Nat.le_mul_of_pos_left (2^b) g
  have v := Nat.le_mul_of_pos_right (2^a) h
  rw [pow_succ,pow_add]
  cases op with
  | plus => exact (Int.natAbs_add_le x y).trans_lt (by omega)
  | minus => exact (Int.natAbs_sub_le x y).trans_lt (by omega)
  | times =>
    rw [Op.run,Int.natAbs_mul]
    exact (Nat.mul_le_mul l.le r.le).trans_lt (by nlinarith)
  | quot => exact (Int.natAbs_ediv_le_natAbs x y).trans_lt (by omega)
  | rem =>
    change (x%y).natAbs < _
    by_cases hz : y = 0
    · rw [hz,Int.emod_zero]; omega
    have := Int.emod_lt x hz
    have := Int.emod_nonneg x hz
    omega

theorem Expr.bound (p : Expr) : ∃ c d : ℕ, ∀ x : Input,
    (p.eval x).natAbs < 2^(c*width x.n) ∧ p.cost x ≤ d*(width x.n)^2 := by
  induction p with
  | get a => exact ⟨1,1,fun x => by simpa [eval,cost] using atom_bound x a⟩
  | run op l r ih il =>
    obtain ⟨a,b,h⟩ := ih
    obtain ⟨c,d,g⟩ := il
    refine ⟨a+c+1,b+d+(a+c+4)^2,fun x => ?_⟩
    obtain ⟨u,v⟩ := h x
    obtain ⟨y,z⟩ := g x
    have w : 2 ≤ width x.n := by unfold width; omega
    constructor
    · refine (op_bound op u y).trans_le (Nat.pow_le_pow_right (by decide) ?_)
      rw [Nat.add_mul,Nat.add_mul,one_mul]; omega
    have aux (m k : ℕ) (e : m < 2^k) : width m ≤ k+2 := by
      by_cases hm : m = 0
      · simp [hm,width]
      exact Nat.add_le_add_right (Nat.log_lt_of_lt_pow hm e).le _
    have sum : width (l.eval x).natAbs + width (r.eval x).natAbs ≤ (a+c+4)*width x.n := by
      rw [Nat.add_mul,Nat.add_mul]
      have := aux _ _ u
      have := aux _ _ y
      omega
    rw [cost,Nat.add_mul,Nat.add_mul,← mul_pow]
    exact Nat.add_le_add (Nat.add_le_add v z) (Nat.pow_le_pow_left sum 2)

end GrowingDegree.Cover.Access
