module

public import TripleAccess

/-! Compile a component to arithmetic operations on four digits. -/
@[expose] public section
namespace GrowingDegree.Triple.Access
open Cover (Point Label center move)
open Cover.Access (Op)
open Family

def Code (f : Input → ℤ) := ∃ p : Expr, ∀ x, p.eval x = f x
def NatCode (f : Input → ℕ) := Code fun x => (f x : ℤ)
def PointCode (f : Input → Point) :=
  Code (fun x => (f x).1) ∧ Code (fun x => (f x).2)
variable {f g : Input → ℤ} {u v : Input → ℕ}

theorem Code.run (a : Code f) (b : Code g) (op : Op) :
    Code fun x => op.run (f x) (g x) := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  exact ⟨.run op p q,by intro x; rw [Expr.eval,hp,hq]⟩

theorem Code.add (a : Code f) (b : Code g) : Code fun x => f x + g x := a.run b .plus
theorem Code.sub (a : Code f) (b : Code g) : Code fun x => f x - g x := a.run b .minus
theorem Code.mul (a : Code f) (b : Code g) : Code fun x => f x * g x := a.run b .times

theorem NatCode.int (a : NatCode u) : Code (fun x => (u x:ℤ)) := a

theorem NatCode.add (a : NatCode u) (b : NatCode v) : NatCode fun x => u x + v x := by
  unfold NatCode; push_cast; exact a.int.add b.int

theorem NatCode.mul (a : NatCode u) (b : NatCode v) : NatCode fun x => u x * v x := by
  unfold NatCode; push_cast; exact a.int.mul b.int

theorem NatCode.div (a : NatCode u) (b : NatCode v) : NatCode fun x => u x / v x := by
  unfold NatCode; simp only [Int.natCast_ediv]; exact a.int.run b.int .quot

theorem NatCode.mod (a : NatCode u) (b : NatCode v) : NatCode fun x => u x % v x := by
  unfold NatCode; simp only [Int.natCast_emod]; exact a.int.run b.int .rem

theorem slotCode : NatCode (fun x => x.slot.val) := ⟨.get .slot,fun _ => rfl⟩
theorem rowCode : NatCode (fun x => x.row.val) := ⟨.get .row,fun _ => rfl⟩
theorem zero : Code (fun _ => 0) := ⟨.get (.small 0),fun _ => rfl⟩
theorem one : Code (fun _ => 1) := ⟨.get (.small 1),fun _ => rfl⟩
theorem two : Code (fun _ => 2) := ⟨.get (.small 2),fun _ => rfl⟩
theorem four : Code (fun _ => 4) := ⟨.get (.small 4),fun _ => rfl⟩
theorem five : Code (fun _ => 5) := ⟨.get (.small 5),fun _ => rfl⟩

theorem three : Code (fun _ => 3) := ⟨.get (.small 3),fun _ => rfl⟩
theorem lengthCode : NatCode (fun x => x.q) := ⟨.get .length,fun _ => rfl⟩

def rowType (x : Input) := (finProdFinEquiv.symm x.row).1

theorem centerCode : Code (fun x => center (Sheets.tag (rowType x) x.slot)) := by
  have t := three.mul ((three.mul (rowCode.div lengthCode).int).add slotCode.int)
  simp only [Sheets.tag,center,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  exact four.mul ((five.mul t).add zero)

theorem transform {p : Input → Point} {i : Input → Label}
    (c : Code (fun x => center (i x))) (a : PointCode p) :
    PointCode (fun x => move (i x) (p x)) := by
  have d := a.1.sub (c.mul a.2)
  have y := (two.mul d).sub a.2
  exact ⟨d.add (c.mul y),y⟩

variable {b : ℕ}

theorem radixCode (h : b = 2 ∨ b = 3) : NatCode (fun x => b^scale x.q) := by
  rcases h with rfl|rfl
  · exact ⟨.get .two,fun _ => rfl⟩
  exact ⟨.get .three,fun _ => rfl⟩

theorem sizeCode (h : b = 2 ∨ b = 3) : NatCode (fun x => b^count x.q) := by
  have a := radixCode h
  have e (x : Input) : b^count x.q = b^scale x.q*b^scale x.q*(b^scale x.q*b^scale x.q) := by
    rw [← pow_add,← pow_add]
    unfold count
    congr 1
    omega
  simp only [e]
  exact (a.mul a).mul (a.mul a)

theorem digit (h : b = 2 ∨ b = 3) (hb : 2 ≤ b) (a : Code f) :
    NatCode fun x => (Digits.low hb (scale x.q) (f x)).val := by
  have eq (x : Input) : ((Digits.low hb (scale x.q) (f x)).val:ℤ) =
      f x/b % (↑(b^scale x.q:ℕ):ℤ) := by
    simp only [Digits.low,Nat.cast_pow,Int.toNat_of_nonneg
      (Int.emod_nonneg (f x/b) (by positivity : (b:ℤ)^scale x.q ≠ 0))]
  have c : Code (fun _ => (b:ℤ)) := by rcases h with rfl|rfl; exact two; exact three
  unfold NatCode
  simp only [eq]
  exact (a.run c .quot).run (radixCode h).int .rem

def column (hb : 2 ≤ b) (x : Input) (c : Point) (v : ℕ) :=
  let r := b^scale x.q
  let p : Point := (c.1+(b:ℤ)*(v/r:ℕ),c.2+(b:ℤ)*(v%r:ℕ))
  let w := Digits.encode hb (scale x.q)
    (move Digits.ref (move (Sheets.tag (rowType x) x.slot) p))
  w.2.val + r * w.1.val

theorem columnCode (h : b = 2 ∨ b = 3) (hb : 2 ≤ b) (a : NatCode u)
    {c : Point} (l : Code fun _ => c.1) (r : Code fun _ => c.2) :
    NatCode fun x => column hb x c (u x) := by
  have k : Code (fun _ => (b:ℤ)) := by rcases h with rfl|rfl; exact two; exact three
  have z := radixCode h
  have e : Code (fun _ => center Digits.ref) := zero
  have p : PointCode (fun x => (c.1+(b:ℤ)*(u x/b^scale x.q:ℕ),
      c.2+(b:ℤ)*(u x%b^scale x.q:ℕ))) :=
    ⟨l.add (k.mul (a.div z).int),r.add (k.mul (a.mod z).int)⟩
  have w := transform (i := fun _ => Digits.ref) e (transform centerCode p)
  exact (digit h hb w.2).add (z.mul (digit h hb w.1))

def component (hb : 2 ≤ b) (x : Input) (v : ℕ) :=
  let z := b^scale x.q * b^scale x.q
  let w := v % b^count x.q
  (column hb x (0,1) (w%z) + z * column hb x (1,0) (w/z)) +
    b^count x.q * (v / b^count x.q)

theorem componentCode (h : b = 2 ∨ b = 3) (hb : 2 ≤ b) (a : NatCode u) :
    NatCode fun x => component hb x (u x) := by
  have z := (radixCode h).mul (radixCode h)
  have w := a.mod (sizeCode h)
  have l := columnCode h hb (w.div z) (c := (1,0)) one zero
  have r := columnCode h hb (w.mod z) (c := (0,1)) zero one
  exact (r.add (z.mul l)).add ((sizeCode h).mul (a.div (sizeCode h)))

end GrowingDegree.Triple.Access
