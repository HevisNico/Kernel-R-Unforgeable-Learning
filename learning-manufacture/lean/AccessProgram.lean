module

public import AccessModel

/-! Compilation of mixed-radix indexing and modular involutions to
fixed arithmetic expressions. -/
@[expose] public section
namespace GrowingDegree.Cover.Access

def Code (f : Input → ℤ) := ∃ p : Expr, ∀ x, p.eval x = f x
def NatCode (f : Input → ℕ) := Code fun x => (f x : ℤ)
def PointCode (f : Input → Point) :=
  Code (fun x => (f x).1) ∧ Code (fun x => (f x).2)
def FrameCode (f : (x : Input) → Frame (bits x.n)) :=
  NatCode (fun x => (f x).1.1.val) ∧ NatCode (fun x => (f x).1.2.val) ∧
  NatCode (fun x => (f x).2.1.val) ∧ NatCode (fun x => (f x).2.2.val)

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

theorem baseCode : NatCode (fun x => 2^bits x.n) := ⟨.get .base,fun _ => rfl⟩
theorem slotCode : NatCode (fun x => x.slot.val) := ⟨.get .slot,fun _ => rfl⟩
theorem rowCode : NatCode (fun x => x.row.val) := ⟨.get .row,fun _ => rfl⟩
theorem zero : Code (fun _ => 0) := ⟨.get (.small 0),fun _ => rfl⟩
theorem one : Code (fun _ => 1) := ⟨.get (.small 1),fun _ => rfl⟩
theorem two : Code (fun _ => 2) := ⟨.get (.small 2),fun _ => rfl⟩
theorem four : Code (fun _ => 4) := ⟨.get (.small 4),fun _ => rfl⟩
theorem five : Code (fun _ => 5) := ⟨.get (.small 5),fun _ => rfl⟩

theorem digit (a : Code f) : NatCode fun x => (half (bits x.n) (f x)).val := by
  have eq (x : Input) : ((half (bits x.n) (f x)).val:ℤ) = f x/2 % (↑(2^bits x.n:ℕ):ℤ) := by
    simp only [half,Nat.cast_pow,Nat.cast_ofNat,Int.toNat_of_nonneg
      (Int.emod_nonneg (f x/2) (by positivity : (2:ℤ)^bits x.n ≠ 0))]
  unfold NatCode
  simp only [eq]
  exact (a.run two .quot).run baseCode.int .rem

def tag (x : Input) : Label := ((unpack x.hn x.row).1,x.slot)

theorem readFrame : FrameCode (fun x => (unpack x.hn x.row).2) := by
  have b := baseCode.mul baseCode
  have z := rowCode.mod (b.mul b)
  exact ⟨(z.div b).div baseCode,(z.div b).mod baseCode,
    (z.mod b).div baseCode,(z.mod b).mod baseCode⟩

theorem centerCode : Code (fun x => center (tag x)) := by
  have b := baseCode.mul baseCode
  exact four.mul ((five.mul (rowCode.div (b.mul b)).int).add slotCode.int)

theorem transform {p : Input → Point} (a : PointCode p) :
    PointCode (fun x => move (tag x) (p x)) := by
  have d := a.1.sub (centerCode.mul a.2)
  have y := (two.mul d).sub a.2
  exact ⟨d.add (centerCode.mul y),y⟩

theorem writeFrame :
    FrameCode (fun x => shift (tag x) (unpack x.hn x.row).2) := by
  obtain ⟨a,b,c,d⟩ := readFrame
  have g : PointCode (fun x => expand (1,0) (unpack x.hn x.row).2.1) :=
    ⟨one.add (two.mul a.int),zero.add (two.mul b.int)⟩
  have h : PointCode (fun x => expand (0,1) (unpack x.hn x.row).2.2) :=
    ⟨zero.add (two.mul c.int),one.add (two.mul d.int)⟩
  exact ⟨digit (transform g).1,digit (transform g).2,digit (transform h).1,digit (transform h).2⟩

theorem entryCode : NatCode fun x => (host x.n x.hn x.row x.slot).val := by
  obtain ⟨a,b,c,d⟩ := writeFrame
  have z := baseCode.mul baseCode
  have left := b.add (baseCode.mul a)
  have right := d.add (baseCode.mul c)
  exact (right.add (z.mul left)).add ((z.mul z).mul slotCode)

theorem direct_access : ∃ p : Expr, ∃ d : ℕ, ∀ x : Input,
    p.eval x = (host x.n x.hn x.row x.slot).val ∧ p.cost x ≤ d*(width x.n)^2 := by
  obtain ⟨p,hp⟩ := entryCode
  obtain ⟨_,d,h⟩ := p.bound
  exact ⟨p,d,fun x => ⟨hp x,(h x).2⟩⟩

end GrowingDegree.Cover.Access
