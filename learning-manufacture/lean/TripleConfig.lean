module

public import TripleSheets

/-! The simple regular model. Every labelled matching has at most one
host, so the uniform distribution counts matchings without multiplicity. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.Triple
open scoped Classical

abbrev Slot (m : ℕ) := Fin m × Fin 3

structure Config (n m : ℕ) where
  e : Matching n m
  H : Host n m
  realizes : ∀ s : Slot m, (e s).1 = H s.1 s.2
  simple : Simple H

namespace Config
variable {n m : ℕ} (c : Config n m)

theorem inj : Function.Injective (Config.e (n := n) (m := m)) := by
  rintro ⟨e,H,h,_⟩ ⟨f,G,g,_⟩ (eq : e = f)
  subst f
  have t : H = G := by
    funext j
    exact Function.Embedding.ext fun a => (h (j,a)).symm.trans (g (j,a))
  subst G
  rfl

instance : Fintype (Config n m) := Fintype.ofInjective _ inj

def slots (S : Finset (Fin n)) : Finset (Slot m) :=
  (S ×ˢ Finset.univ).image c.e.symm

@[simp] theorem mem_slots {S : Finset (Fin n)} {s : Slot m} :
    s ∈ c.slots S ↔ c.H s.1 s.2 ∈ S := by
  simp [slots,Equiv.symm_apply_eq,c.realizes]

theorem size (S : Finset (Fin n)) : (c.slots S).card = S.card * 4 := by
  simp [slots,Finset.card_image_of_injective _ c.e.symm.injective]

def rows (S : Finset (Fin n)) := (c.slots S).image Prod.fst

theorem mem_rows {S : Finset (Fin n)} {j : Fin m} :
    j ∈ c.rows S ↔ ∃ a, c.H j a ∈ S := by
  simp [rows,Finset.mem_image,Prod.exists]

def ball (j : Fin m) (r : ℕ) :=
  Finset.univ.filter fun v => Near c.H j ∅ r v

@[simp] theorem mem_ball {j : Fin m} {r : ℕ} {v} :
    v ∈ c.ball j r ↔ Near c.H j ∅ r v := by simp [ball]

theorem volume (j : Fin m) (r : ℕ) : (c.ball j r).card ≤ 3 * 12^r := by
  induction r with
  | zero =>
    have sub : c.ball j 0 ⊆ Finset.univ.image (c.H j) := by
      intro v hv
      cases (c.mem_ball).mp hv with
      | root a => exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩
    exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by simp))
  | succ r ih =>
    let T := c.rows (c.ball j r) ×ˢ (Finset.univ : Finset (Fin 3))
    have sub : c.ball j (r+1) ⊆ T.image (fun s => c.H s.1 s.2) := by
      intro v hv
      apply Finset.mem_image.mpr
      cases (c.mem_ball).mp hv with
      | root a => exact ⟨(j,a),Finset.mem_product.mpr
          ⟨(c.mem_rows).mpr ⟨a,(c.mem_ball).mpr (.root a)⟩,Finset.mem_univ _⟩,rfl⟩
      | @step _ k _ a b h => exact ⟨(k,b),Finset.mem_product.mpr
          ⟨(c.mem_rows).mpr ⟨a,(c.mem_ball).mpr h⟩,Finset.mem_univ _⟩,rfl⟩
    refine (Finset.card_le_card sub).trans (Finset.card_image_le.trans ?_)
    have b : (c.rows (c.ball j r)).card ≤ (c.ball j r).card * 4 :=
      Finset.card_image_le.trans (c.size _).le
    simp only [T,Finset.card_product,Finset.card_univ,Fintype.card_fin,pow_succ]
    omega

def zone (j : Fin m) (r : ℕ) :=
  c.rows (c.ball j r) ×ˢ (Finset.univ : Finset (Fin 3))

theorem zone_size (j : Fin m) (r : ℕ) : (c.zone j r).card ≤ 36 * 12^r := by
  have b : (c.rows (c.ball j r)).card ≤ (c.ball j r).card * 4 :=
    Finset.card_image_le.trans (c.size _).le
  have h := c.volume j r
  simp only [zone,Finset.card_product,Finset.card_univ,Fintype.card_fin]
  omega

theorem outside {j : Fin m} {r} {s : Slot m} (h : s ∉ c.zone j r) (a : Fin 3) :
    ¬ Near c.H j ∅ r (c.H s.1 a) :=
  fun g => h (Finset.mem_product.mpr ⟨(c.mem_rows).mpr ⟨a,(c.mem_ball).mpr g⟩,Finset.mem_univ _⟩)

end Config
end GrowingDegree.Triple
