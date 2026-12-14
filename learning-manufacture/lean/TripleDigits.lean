module

public import TripleSheets

/-! Four independent digits in either radix two or radix three.
The same integral reflections give covers of coprime cardinalities. -/
@[expose] public section
namespace GrowingDegree.Triple.Digits
open Cover Sheets

abbrev Col (b s : ℕ) := Fin (b^s) × Fin (b^s)
abbrev State (b s : ℕ) := Col b s × Col b s
def M (b s : ℕ) : ℤ := (b:ℤ)*(b:ℤ)^s
def ref : Label := (0,0)
variable {b s : ℕ}

def low (hb : 2 ≤ b) (s : ℕ) (x : ℤ) : Fin (b^s) :=
  ⟨((x/b) % (b^s:ℤ)).toNat,by
    have e := Int.emod_lt_of_pos (x/b) (by positivity : 0 < (b:ℤ)^s)
    have h := Int.emod_nonneg (x/b) (by positivity : (b:ℤ)^s ≠ 0)
    have g : (↑(b^s:ℕ):ℤ) = (b:ℤ)^s := by simp
    omega⟩

def expand (c : Point) (v : Col b s) : Point :=
  (c.1+(b:ℤ)*v.1.val,c.2+(b:ℤ)*v.2.val)

def encode (hb : 2 ≤ b) (s : ℕ) (p : Point) : Col b s := (low hb s p.1,low hb s p.2)

private theorem round_trip (hb : 2 ≤ b) (s : ℕ) (x c : ℤ) (h : x%b = c) :
    c + (b:ℤ)*(low hb s x).val ≡ x [ZMOD M b s] := by
  rw [Int.modEq_iff_dvd]
  refine ⟨x/b/(b:ℤ)^s,?_⟩
  simp only [low,M,Int.toNat_of_nonneg (Int.emod_nonneg (x/b)
    (by positivity : (b:ℤ)^s ≠ 0))]
  have e := congrArg (fun z : ℤ => (b:ℤ)*z) (Int.emod_add_mul_ediv (x/b) ((b:ℤ)^s))
  have f := Int.emod_add_mul_ediv x b
  linarith

def Legal (b : ℕ) (i : Label) := center i ≡ 0 [ZMOD (b:ℤ)]

theorem tag_ok (h : b = 2 ∨ b = 3) (i : Fin 4) (a : Fin 3) : Legal b (tag i a) := by
  unfold Legal center tag
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  rcases h with rfl|rfl <;> norm_num [Int.ModEq] <;> omega

theorem ref_ok (b : ℕ) : Legal b ref := by simp [Legal,ref,center,Int.ModEq]

private theorem mod_ref {i : Label} (hi : Legal b i) (p : Point) :
    Same b (move i p) (move ref p) := by
  have g : center i ≡ center ref [ZMOD (b:ℤ)] := hi
  have d := (Int.ModEq.refl p.1).sub (g.mul (Int.ModEq.refl p.2))
  have y := ((Int.ModEq.refl 2).mul d).sub (Int.ModEq.refl p.2)
  exact ⟨d.add (g.mul y),y⟩

theorem norm {i j : Label} (hi : Legal b i) (hj : Legal b j) (p : Point) :
    Same b (move i (move j p)) p := by
  have h := (mod_ref hi (move j p)).trans ((mod_ref hj p).apply ref)
  rwa [twice] at h

theorem reduce (hb : 2 ≤ b) {i j : Label} (hi : Legal b i) (hj : Legal b j)
    (c : Point) (hc : c = (1,0) ∨ c = (0,1)) (v : Col b s) :
    let p := move i (move j (expand c v))
    Same (M b s) (expand c (encode hb s p)) p := by
  let p := move i (move j (expand c v))
  have g := norm hi hj (expand c v)
  have f (x t : ℤ) (a : ℕ) (e : x ≡ t + (b:ℤ)*a [ZMOD (b:ℤ)]) (ht : t = 0 ∨ t = 1) :
      x % b = t := by
    change x % b = (t + (b:ℤ)*a) % b at e
    rw [e,Int.add_mul_emod_self_left,Int.emod_eq_of_lt] <;> omega
  exact ⟨round_trip hb s _ _ (f p.1 c.1 _ g.1 (by rcases hc with rfl|rfl <;> simp)),
    round_trip hb s _ _ (f p.2 c.2 _ g.2 (by rcases hc with rfl|rfl <;> simp))⟩

private theorem recover (hb : 2 ≤ b) {c : ℤ} {x y : Fin (b^s)}
    (h : c+(b:ℤ)*x.val ≡ c+(b:ℤ)*y.val [ZMOD M b s]) : x = y := by
  have a : (x.val:ℤ) < (b:ℤ)^s := by exact_mod_cast x.isLt
  have d : (y.val:ℤ) < (b:ℤ)^s := by exact_mod_cast y.isLt
  have g : (x.val:ℤ) ≡ y.val [ZMOD (b:ℤ)^s] := by
    obtain ⟨z,hz⟩ := h.dvd
    rw [Int.modEq_iff_dvd]
    refine ⟨z,mul_left_cancel₀ (by positivity : (b:ℤ) ≠ 0) ?_⟩
    unfold M at hz
    linarith
  unfold Int.ModEq at g
  rw [Int.emod_eq_of_lt (by positivity) a,Int.emod_eq_of_lt (by positivity) d] at g
  exact Fin.ext (by exact_mod_cast g)

def turn (hb : 2 ≤ b) (i j : Label) (v : State b s) : State b s :=
  (encode hb s (move i (move j (expand (1,0) v.1))),
    encode hb s (move i (move j (expand (0,1) v.2))))

theorem inverse (hb : 2 ≤ b) {i j : Label} (hi : Legal b i) (hj : Legal b j)
    (v : State b s) : turn hb j i (turn hb i j v) = v := by
  have aux (c : Point) (hc : c = (1,0) ∨ c = (0,1)) (u : Col b s) :
      encode hb s (move j (move i (expand c (encode hb s (move i (move j (expand c u))))))) = u := by
    have g := ((reduce hb hi hj c hc u).apply i).apply j
    rw [twice,twice] at g
    have h := (reduce hb hj hi c hc _).trans g
    exact Prod.ext (recover hb h.1) (recover hb h.2)
  exact Prod.ext (aux _ (.inl rfl) _) (aux _ (.inr rfl) _)

end GrowingDegree.Triple.Digits
