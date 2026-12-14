module

public import TripleHybrid

/-! The ternary product bound on sufficiently large tree neighbourhoods. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.Triple
open scoped Classical
variable {n m R d : ℕ} {H : Host n m} {j k : Fin m}

theorem smaller {r : ℕ} (clean : Clean H j R) (h : r ≤ R) : Clean H j r := by
  intro k ne a b u v
  exact clean k ne a b (u.extend (by rfl) (by omega)) (v.extend (by rfl) h)

def rank (H : Host n m) (j : Fin m) (R : ℕ) (k : Fin m) :=
  if h : ∃ a, Edge H j R k a then Distance H j R (H k h.choose) + 1 else 0

theorem rank_edge (clean : Clean H j R) {a} (e : Edge H j R k a) :
    rank H j R k = Distance H j R (H k a) + 1 := by
  have h : ∃ a, Edge H j R k a := ⟨_,e⟩
  rw [rank,dite_eq_left h,e.unique clean h.choose_spec |>.symm]

theorem ranked {B : Finset (Fin m)} (clean : Clean H j R)
    (near : ∀ k ∈ B, k ≠ j → ∃ a, Edge H j R k a) : Ranked H B := by
  refine ⟨rank H j R,?_⟩
  intro k hk
  by_cases h : k = j
  · subst k
    have root : rank H j R j = 0 := by
      rw [rank,dite_eq_right (by rintro ⟨_,e⟩; exact e.other rfl)]
    refine ⟨0,1,by decide,?_⟩
    intro i _ l hl ne w _
    obtain ⟨a,e⟩ := near l hl ne
    rw [root,rank_edge clean e]
    omega
  obtain ⟨a,e⟩ := near k hk h
  have slots : ∀ a : Fin 3, ∃ u v : Fin 3, u ≠ v ∧ u ≠ a ∧ v ≠ a := by decide
  obtain ⟨u,v,ne,hu,hv⟩ := slots a
  refine ⟨u,v,ne,?_⟩
  intro i hi
  have diff : i ≠ a := hi.elim (fun eq => eq.symm ▸ hu) (fun eq => eq.symm ▸ hv)
  intro l hl nk w eq
  have inc := e.increase clean diff
  have nj : l ≠ j := by
    intro eq'
    subst l
    rw [← eq,base] at inc
    omega
  obtain ⟨b,f⟩ := near l hl nj
  have wb : w = b := by
    by_contra ng
    exact nk (f.child_unique clean e ng diff eq)
  subst w
  rw [rank_edge clean e,rank_edge clean f,eq,inc]
  omega


theorem ranked_exceptions (large : ∀ j, Clean H j (R+1+(R+1)+1))
    (pin : Pin n) : Ranked H (exceptions H R pin) := by
  let B := exceptions H R pin
  have mem (k) (hk : k ∈ B) : ∃ v b, pin = some (v,b) ∧ Near H k ∅ (R+1) v := by
    by_contra g
    apply (Finset.mem_filter.mp hk).2
    exact ⟨smaller (large k) (by omega),fun v h b e => g ⟨v,b,e,h⟩⟩
  by_cases h : B.Nonempty
  · obtain ⟨j,hj⟩ := h
    refine ranked (large j) ?_
    intro k hk ne
    obtain ⟨v,b,eq,hv⟩ := mem j hj
    obtain ⟨w,c,eq',hw⟩ := mem k hk
    have e := (Prod.mk.inj (Option.some.inj (eq.symm.trans eq'))).1
    subst w
    exact orient ne ((hw.reverse hv 0).dist _)
  exact ⟨fun _ => 0,fun k hk => (h ⟨k,hk⟩).elim⟩

theorem girth_bound (large : ∀ j, Clean H j (R+1+(R+1)+1)) (hd : 2 ≤ d)
    (room : 59 * 4^TriSum.needed d ≤ 2^R) :
    Fools H d (m*(1/2:ℝ)^d) :=
  finite_B hd room fun π => (ranked_exceptions large π).two

def Simple (H : Host n m) :=
  ∀ j k, (∀ a, ∃ b, H j a = H k b) → j = k

theorem simple (clean : ∀ j, Clean H j R) : Simple H := by
  intro j k hit
  by_contra ne
  obtain ⟨a,u⟩ := hit 0
  obtain ⟨b,v⟩ := hit 1
  have h := clean k j ne 0 1 (by rw [u]; exact .root a) (by rw [v]; exact .root b)
  contradiction

end GrowingDegree.Triple
