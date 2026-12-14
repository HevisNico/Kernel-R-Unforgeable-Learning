module

public import TripleConfig

/-! A switching that preserves both simplicity constraints. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.Triple.Config
open scoped Classical
variable {n m : ℕ} (c : Config n m) {s t : Slot m}

def Apart (s t : Slot m) :=
  ∀ (k : Fin m) (a b i j : Fin 3), c.H k i = c.H s.1 a → c.H k j ≠ c.H t.1 b

theorem apart (h : t ∉ c.zone s.1 1) : c.Apart s t := by
  intro k a b i j e f
  apply c.outside h b
  rw [← f]
  exact .step (by simp) i j (by rw [e]; exact .root a)

variable {c}
theorem Apart.symm (h : c.Apart s t) : c.Apart t s :=
  fun k a b i j e f => h k b a j i f e

theorem Apart.diff (h : c.Apart s t) (i j) : c.H s.1 i ≠ c.H t.1 j :=
  h _ i j i i rfl

theorem Apart.ne (h : c.Apart s t) : s.1 ≠ t.1 :=
  fun e => h.diff 0 0 (by rw [e])

variable (c)
def val (s t : Slot m) (k : Fin m) (a : Fin 3) := (c.e (Equiv.swap s t (k,a))).1

theorem rev (k a) : c.val s t k a = c.val t s k a := by
  rw [val,Equiv.swap_comm,val]

theorem same {k : Fin m} (hs : k ≠ s.1) (ht : k ≠ t.1) (a) :
    c.val s t k a = c.H k a := by
  rw [val,Equiv.swap_apply_of_ne_of_ne (fun h => hs (congrArg Prod.fst h))
    (fun h => ht (congrArg Prod.fst h)),c.realizes]

theorem moved (s t) : c.val s t s.1 s.2 = c.H t.1 t.2 := by
  simp [val,c.realizes]

variable {c}
theorem Apart.fixed (h : c.Apart s t) {a} (ne : a ≠ s.2) :
    c.val s t s.1 a = c.H s.1 a := by
  rw [val,Equiv.swap_apply_of_ne_of_ne (fun (e : (s.1,a) = s) => ne (congrArg Prod.snd e))
    (fun (e : (s.1,a) = t) => h.ne (by have z := congrArg Prod.fst e; exact z)),c.realizes]

theorem Apart.first (h : c.Apart s t) : Function.Injective (c.val s t s.1) := by
  intro a b eq
  by_cases ha : a = s.2
  · subst a
    by_contra hb
    rw [c.moved,h.fixed (Ne.symm hb)] at eq
    exact h.symm.diff _ _ eq
  by_cases hb : b = s.2
  · subst b
    rw [c.moved,h.fixed ha] at eq
    exact (h.diff _ _ eq).elim
  rw [h.fixed ha,h.fixed hb] at eq
  exact (c.H _).injective eq

theorem Apart.injective (h : c.Apart s t) (k) : Function.Injective (c.val s t k) := by
  by_cases u : k = s.1
  · rw [u]; exact h.first
  by_cases v : k = t.1
  · rw [v,show c.val s t = c.val t s by funext l a; exact c.rev l a]
    exact h.symm.first
  rw [show c.val s t k = c.H k from funext (c.same u v)]
  exact (c.H _).injective

theorem Apart.unique (h : c.Apart s t) (k)
    (hit : ∀ a, ∃ b, c.val s t s.1 a = c.val s t k b) : s.1 = k := by
  by_contra ne
  obtain ⟨i,hi⟩ := hit s.2
  rw [c.moved] at hi
  by_cases e : k = t.1
  · subst k
    rw [c.rev] at hi
    by_cases g : i = t.2
    · rw [g,c.moved] at hi
      exact h.symm.diff _ _ hi
    rw [h.symm.fixed g] at hi
    exact g ((c.H _).injective hi.symm)
  obtain ⟨a,ha⟩ := exists_ne s.2
  obtain ⟨j,hj⟩ := hit a
  rw [h.fixed ha,c.same (Ne.symm ne) e] at hj
  rw [c.same (Ne.symm ne) e] at hi
  exact h k a t.2 j i hj.symm hi.symm

theorem Apart.unique' (h : c.Apart s t) (k)
    (hit : ∀ a, ∃ b, c.val s t t.1 a = c.val s t k b) : t.1 = k := by
  apply h.symm.unique
  simpa only [show c.val t s = c.val s t by funext l a; exact c.rev l a] using hit

theorem Apart.simple (h : c.Apart s t) :
    Simple (fun k => ⟨c.val s t k,h.injective k⟩) := by
  intro j k hit
  change ∀ a, ∃ b, c.val s t j a = c.val s t k b at hit
  have back : ∀ b, ∃ a, c.val s t k b = c.val s t j a := by
    choose f hf using hit
    have inj : Function.Injective f := fun a b e =>
      h.injective j ((hf a).trans (by rw [e,hf b]))
    intro b
    obtain ⟨a,rfl⟩ := (Finite.injective_iff_bijective.mp inj).2 b
    exact ⟨a,(hf a).symm⟩
  by_cases js : j = s.1
  · subst j; exact h.unique k hit
  by_cases jt : j = t.1
  · subst j; exact h.unique' k hit
  by_cases ks : k = s.1
  · subst k; exact (h.unique j back).symm
  by_cases kt : k = t.1
  · subst k; exact (h.unique' j back).symm
  apply c.simple
  simpa only [c.same js jt,c.same ks kt] using hit

def flip (h : c.Apart s t) : Config n m where
  e := (Equiv.swap s t).trans c.e
  H := fun k => ⟨c.val s t k,h.injective k⟩
  realizes _ := rfl
  simple := h.simple

theorem restore (h : c.Apart s t) :
    (Equiv.swap s t).trans (flip h).e = c.e := by
  ext x
  all_goals simp [flip]

end GrowingDegree.Triple.Config
