module

public import HostRouting
public import TriSumExplicit

/-! Derive the deterministic hypotheses from separation of linear and
product positions and the deleted-row test on larger balls. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.TriSum.Oriented
open scoped Classical
variable {n m R : ℕ} {H : Host n m} {j k : Fin m}

def Separated (H : Host n m) :=
  ∀ k a, 3 ≤ a.val → ∀ l, H k a ≠ H l 0

theorem classes (sep : Separated H) (clean : Clean H j R) {d : ℕ} (h : 2*needed d ≤ R) :
    ClassPlan (plans H R j) d := by
  rw [plans,dite_eq_left clean]
  refine ⟨h,fun v => ∃ l, v = H l 0,?_⟩
  rintro s p f ⟨k,a,_,b,rfl,rfl,_⟩
  exact ⟨fun ⟨l,u⟩ => sep k a b l u,0,k,rfl⟩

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
    intro i hi
    refine ⟨by rcases hi with rfl|rfl <;> decide,?_⟩
    intro l hl ne w _
    obtain ⟨a,e⟩ := near l hl ne
    rw [root,rank_edge clean e]
    omega
  obtain ⟨a,e⟩ := near k hk h
  have slots : ∀ a : Fin 5, ∃ u v : Fin 5, u ≠ v ∧ u ≠ a ∧ v ≠ a ∧
      u.val < 3 ∧ v.val < 3 := by decide
  obtain ⟨u,v,ne,hu,hv,lu,lv⟩ := slots a
  refine ⟨u,v,ne,?_⟩
  intro i hi
  have diff : i ≠ a := hi.elim (fun eq => eq.symm ▸ hu) (fun eq => eq.symm ▸ hv)
  refine ⟨by rcases hi with rfl|rfl <;> assumption,?_⟩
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
    (pin : Pin n) : Ranked H (exceptions H (plans H R) pin) := by
  let B := exceptions H (plans H R) pin
  have mem (k) (hk : k ∈ B) : k ∈ nearby H R pin := by
    have t := Finset.mem_union.mp (covered pin hk)
    exact t.resolve_left (fun g => (Finset.mem_filter.mp g).2 (smaller (large k) (by omega)))
  by_cases h : B.Nonempty
  · obtain ⟨j,hj⟩ := h
    refine ranked (large j) ?_
    intro k hk ne
    have a := mem j hj
    have b := mem k hk
    cases pin with
    | none => simp [nearby] at a
    | some p =>
      have u := (Finset.mem_filter.mp b).2.reverse (Finset.mem_filter.mp a).2 0
      exact orient ne (u.dist _)
  exact ⟨fun _ => 0,fun k hk => (h ⟨k,hk⟩).elim⟩

theorem explicit_bound {H : Host n (2*n)} (sep : Separated H)
    (large : ∀ j, Clean H j (R+1+(R+1)+1)) {d : ℕ} (hd : 2 ≤ d) (room : 2*needed d ≤ R) :
    Fools H d (2*n*(1/2:ℝ)^d) :=
  deterministic_bound (plans H R) hd
    (fun j _ => classes sep (smaller (large j) (by omega)) room) (ranked_exceptions large)

end GrowingDegree.TriSum.Oriented
