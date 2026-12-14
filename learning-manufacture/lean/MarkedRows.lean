module

public import EventBounds

/-! A marked cell consists of a full ordered row and a reservation bit.
There are six linear buckets and two active product buckets at a vertex. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.TriSum.Marked
open Events Real
open scoped Classical

variable {n : ℕ}

abbrev Cell (n : ℕ) := Row n × Bool

def odds (n : ℕ) : ℝ := n / (Fintype.card (Row n) : ℝ)
def density (n : ℕ) := odds n / (1 + odds n)
def cells (n : ℕ) := (Finset.univ : Finset (Cell n)).toList

theorem enough (hn : 5 ≤ n) : n ≤ Fintype.card (Row n) := by
  rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
  have h (k : ℕ) (hk : k < 5) : n.descFactorial k ≤ n.descFactorial (k+1) := by
    rw [Nat.descFactorial_succ]
    exact Nat.le_mul_of_pos_left _ (by omega)
  exact (by simpa using h 1 (by decide) : n ≤ n.descFactorial 2) |>.trans
    ((h 2 (by decide)).trans ((h 3 (by decide)).trans (h 4 (by decide))))

theorem density_range (hn : 5 ≤ n) :
    0 ≤ density n ∧ density n ≤ 1 ∧ 2*density n ≤ 1 := by
  have hc : (n:ℝ) ≤ Fintype.card (Row n) := by exact_mod_cast enough hn
  have h : odds n ≤ 1 := div_le_one_of_le₀ hc (by positivity)
  have nn : 0 ≤ odds n := by unfold odds; positivity
  unfold density
  exact ⟨by positivity,div_le_one_of_le₀ (by linarith) (by positivity),
    by rw [← mul_div_assoc,div_le_iff₀ (by positivity)]; linarith⟩

def bucket (v : Fin n) (i : Fin 5) (b : Bool) :=
  Finset.univ.filter fun c : Cell n => (c.1 i,c.2) = (v,b)

theorem bucket_card (v : Fin n) (i : Fin 5) (b : Bool) :
    n * (bucket v i b).card = Fintype.card (Row n) := by
  have same (w : Fin n) (d : Bool) : (bucket w i d).card = (bucket v i b).card := by
    let e := Equiv.prodCongr (Equiv.embeddingCongr (Equiv.refl (Fin 5)) (Equiv.swap w v))
      (Equiv.swap d b)
    refine Finset.card_bij' (fun c _ => e c) (fun c _ => e.symm c) ?_ ?_
      (fun c _ => e.symm_apply_apply c) (fun c _ => e.apply_symm_apply c)
    · intro c hc
      obtain ⟨h,k⟩ := Prod.mk.inj (Finset.mem_filter.mp hc).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      change (Equiv.swap w v (c.1 i),Equiv.swap d b c.2) = _
      rw [h,k,Equiv.swap_apply_left,Equiv.swap_apply_left]
    · intro c hc
      obtain ⟨h,k⟩ := Prod.mk.inj (Finset.mem_filter.mp hc).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      change (Equiv.swap w v (c.1 i),Equiv.swap d b c.2) = _
      rw [h,k,Equiv.swap_apply_right,Equiv.swap_apply_right]
  have h := Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ
    (fun c : Cell n => (c.1 i,c.2))
  change (∑ z : Fin n × Bool, (bucket z.1 i z.2).card) = _ at h
  simp only [same,Finset.sum_const,Finset.card_univ,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin,smul_eq_mul,Finset.mem_univ,
    Finset.filter_true] at h
  rw [mul_right_comm] at h
  omega

theorem bucket_bound (hn : 5 ≤ n) (v : Fin n) (i : Fin 5) (b : Bool)
    (E : Cell n → Event (Cell n)) (inc : ∀ c, Monotone (E c))
    {q : ℝ} (nn : 0 ≤ q) (le : q ≤ 1)
    (h : ∀ c, prob (density n) (cells n) (E c) ≤ q) :
    exp (-q) ≤ 1-prob (density n) (cells n)
      (fun s => ∃ c ∈ bucket v i b, both (hit c) (E c) s) := by
  obtain ⟨a,u,w⟩ := density_range hn
  have pos : 0 < (Fintype.card (Row n) : ℝ) := by
    exact_mod_cast (show 0 < Fintype.card (Row n) by have := enough hn; omega)
  have eq : (bucket v i b).card * odds n = 1 := by
    rw [odds,← mul_div_assoc,mul_comm,div_eq_one_iff_eq pos.ne']
    exact_mod_cast bucket_card v i b
  have r := rows a u w (cells n) (Finset.nodup_toList _) (bucket v i b) E inc
    (by unfold odds; positivity : 0 ≤ odds n) rfl nn le (fun c _ => h c)
  rwa [eq,one_mul] at r

end GrowingDegree.TriSum.Marked
