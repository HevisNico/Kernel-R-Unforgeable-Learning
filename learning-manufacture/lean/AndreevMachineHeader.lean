module

public import AndreevMachineFlat

/-! # A canonical public string

The field order and the dimension are unary and zero-terminated.
The remainder of the string is the row-major incidence matrix.
-/

@[expose] public section
namespace Andreev.Machine.Flat
open BitProgram BitProgram.Forward BitProgram.Gates

def header (n : ℕ) (x : Tape) := List.replicate n true ++ (false :: x)

def splitAtZero (x : Message) : ℕ × Message :=
  let n := BitProgram.first (fun y : Message × ℕ => !(read y.1.2 y.2 false)) x x.1
  (n,x.1-(n+1),x.2.drop (n+1))

theorem split_header (n : ℕ) (x : Tape) : splitAtZero (raw (header n x)) = (n,raw x) := by
  let test (y : Message × ℕ) := !(read y.1.2 y.2 false)
  have length : (header n x).length = n+(x.length+1) := by simp [header]
  have ok : BitProgram.first test (raw (header n x)) (header n x).length = n := by
    apply first_spec _ _ (by omega)
    · simp [test,raw,header,BitProgram.read]
    · intro i hi
      simp [test,raw,header,BitProgram.read,List.getElem?_append_left,hi]
  unfold splitAtZero
  change (BitProgram.first test (raw (header n x)) (header n x).length,_) = _
  dsimp only [raw] at ok ⊢
  rw [ok,length]
  have tail : (header n x).drop (n+1) = x := by
    unfold header
    rw [← List.drop_drop,show n = (List.replicate n true).length from List.length_replicate.symm]
    simp
  rw [tail,show n+(x.length+1)-(n+1) = x.length by omega]

open Fast in
theorem fast_header : Fast (fun x : Message => header x.1 x.2) := by
  let f (z : Message × ℕ × Tape) := true :: z.2.2
  refine iterate fst (Fast.push.comp ((constBool false).pair snd))
    (show Fast f from Fast.push.comp ((constBool true).pair (snd.comp snd)))
    (fun x i => header i x.2) (fun _ => rfl) (fun x i _ => ?_)
    ((Families.Poly.linear.scale 4).add (.const 4)) ?_
  · simp [header,f,List.replicate_succ]
  · rintro ⟨n,l⟩ m h i hi
    simp only [header,tapeBits,List.length_append,List.length_cons,List.length_replicate,
      pair_bits,nat_bits] at *
    omega

open Fast in
theorem fast_split : Fast splitAtZero := by
  have n : Fast (fun x : Message => BitProgram.first
      (fun y : Message × ℕ => !(read y.1.2 y.2 false)) x x.1) :=
    fst.search (((snd.comp fst).get snd (constBool false)).neg)
  exact n.pair ((fst.sub (inc.comp n)).pair (Fast.drop.comp (snd.pair (inc.comp n))))

def publish (z : Output) := header z.1 (header z.2.1 (flatten z.1 z.1 z.2.2))

def parse (x : Message) : Output :=
  let u := splitAtZero x
  let v := splitAtZero u.2
  (u.1,v.1,reshape u.1 u.1 v.2.2)

open Fast in
theorem fast_publish : Fast publish :=
  fast_header.comp (fst.pair (fast_header.comp ((fst.comp snd).pair
    (fast_encode fst fst (snd.comp snd)))))

open Fast in
theorem fast_parse : Fast parse := by
  have u := fst.comp fast_split
  have v := fast_split.comp (snd.comp fast_split)
  exact u.pair ((fst.comp v).pair (fast_decode u u (snd.comp (snd.comp v))))

theorem parse_publish {z : Output} (hs : BitProgram.Verifier.shape z.1 z.1 z.2.2 = true) :
    parse (raw (publish z)) = z := by
  simp only [parse,publish,split_header]
  simp only [raw,left hs]

theorem publish_length (z : Output) : (publish z).length = z.1 + (z.2.1 + (z.1*z.1+1)+1) := by
  simp only [publish,header,List.length_append,List.length_replicate,List.length_cons,length]

end Andreev.Machine.Flat
