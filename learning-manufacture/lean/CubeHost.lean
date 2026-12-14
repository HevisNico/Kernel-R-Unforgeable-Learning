module

public import CubeWire

/-! Regularity is certified by an explicit colouring of the slots.
Surjectivity and the two exact lengths give a perfect matching. -/
@[expose] public section
namespace GrowingDegree.Cube
open Triple

variable {l R : ℕ} {F : Sheets (Fin (count l))}

theorem fresh_simple (g : Sheets.Good F (Aux.bound R))
    {k j : Aux.Key (count l)} (h : ∀ a, ∃ b, extra F k a = extra F j b) : k = j := by
  by_contra ne
  obtain ⟨a,ha⟩ := h 0
  obtain ⟨b,hb⟩ := h 1
  have eq {s t : Fin 3} (hs : s ≠ 2) (e : extra F k s = extra F j t) :
      Aux.host g (finProdFinEquiv k) s = Aux.host g (finProdFinEquiv j) t := by
    have d := fresh_equal (fun u => hs u.2) e
    simp only [Aux.host,Function.Embedding.coeFn_mk,Equiv.symm_apply_apply,d]
  have z := Aux.clean g (finProdFinEquiv j) (finProdFinEquiv k)
    (finProdFinEquiv.injective.ne ne) 0 1
    (by rw [eq (by decide) ha]; exact .root a)
    (by rw [eq (by decide) hb]; exact .root b)
  contradiction

theorem distinct_rows (hl : 0 < l) (g : Sheets.Good F (Aux.bound R))
    (j k : Index l) (h : ∀ a, ∃ b, wire F j a = wire F k b) : j = k := by
  choose f hf using h
  have inj : Function.Injective f := fun a b eq =>
    slots_inj hl g j ((hf a).trans (by rw [eq,hf b]))
  have back (b) : ∃ a, wire F k b = wire F j a := by
    obtain ⟨a,rfl⟩ := (Finite.injective_iff_bijective.mp inj).2 b
    exact ⟨a,(hf a).symm⟩
  rcases j with j|j <;> rcases k with k|k
  · apply congrArg Sum.inl
    apply core_simple
    · exact fun a => ⟨f a,Sum.inl.inj (hf a)⟩
    intro b
    obtain ⟨a,e⟩ := back b
    exact ⟨a,Sum.inl.inj e⟩
  · obtain ⟨a,e⟩ := back 0
    simp [wire,extra] at e
  · have e := hf 0
    simp [wire,extra] at e
  exact congrArg Sum.inr (fresh_simple (k := j) (j := k) g fun a => ⟨f a,hf a⟩)

def host (hl : 0 < l) (g : Sheets.Good F (Aux.bound R)) : Host (30*l+3) (40*l+4) :=
  fun j => ⟨fun a => vertex l (wire F ((index l).symm j) a),
    (vertex l).injective.comp (slots_inj hl g _)⟩

theorem simple (hl : 0 < l) (g : Sheets.Good F (Aux.bound R)) : Simple (host hl g) := by
  intro j k hit
  apply (index l).symm.injective
  apply distinct_rows hl g
  intro a
  obtain ⟨b,h⟩ := hit a
  exact ⟨b,(vertex l).injective h⟩

theorem regular (hl : 0 < l) (g : Sheets.Good F (Aux.bound R)) : Regular (host hl g) := by
  let f := fun z : Fin (40*l+4) × Fin 3 =>
    (host hl g z.1 z.2,port ((index l).symm z.1) z.2)
  have sur : Function.Surjective f := by
    rintro ⟨v,c⟩
    obtain ⟨w,rfl⟩ := (vertex l).surjective v
    have cov : ∃ j a, wire F j a = w ∧ port j a = c := by
      cases w with
      | inl v => exact cover_old F v c
      | inr v => exact cover_new F v c
    obtain ⟨j,a,e,t⟩ := cov
    exact ⟨(index l j,a),by simp [f,host,e,t]⟩
  have bij := (Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨sur,by simp [Fintype.card_prod]; omega⟩
  exact ⟨Equiv.ofBijective f bij,fun _ _ => rfl⟩

end GrowingDegree.Cube
