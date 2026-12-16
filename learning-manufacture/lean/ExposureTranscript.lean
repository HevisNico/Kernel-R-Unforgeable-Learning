module

public import ExposureLaw

/-! Translated table laws imply guarantees for observers with arbitrary
leaf labels. The transcript experiment reveals the output only at the end. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

variable {I O Y : Type} [Fintype I] [DecidableEq I] [Fintype O] [Fintype Y]
  {d e k K : ℕ} {a t δ ν : ℝ}

def TableLaw (f : Bits I → Y) (K : ℕ) (δ : ℝ) : Prop :=
  ∀ s : Finset I, s.card = K → ∀ P : (Bits ↥s → Y) → Prop,
    prob (fun x => P (table f s x)) ≤ prob P + δ

def cost (n k e q : ℕ) (ν t a δ : ℝ) :=
  a + (n.choose (k+e):ℝ) * (risk (2^e) (2^(k+e)) k q ν t a + δ)

theorem table_transfer [Nonempty Y] {f : Bits I → Y} (hl : TableLaw f (k+e) δ)
    (hi : Fintype.card I = k+e+d) {u : O → Y → ℝ} (h : Centered u ν)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (ha : 0 ≤ a)
    {b : Bits I → O} (hb : Policy I O (d+e) b) :
    |𝔼 x, u (b x) (f x)| ≤ cost (Fintype.card I) k e (Fintype.card O) ν t a δ := by
  apply transfer f hi (Nat.le_add_left _ _) u h.bounded ha _ hb
  intro s hs
  refine (hl s hs _).trans (add_le_add_left ?_ δ)
  exact independent (by rwa [Fintype.card_coe]) h ht ht' a

def post (b : Y → Bool) (y : Y) := flag (b y) - 𝔼 z, flag (b z)

theorem post_centered [Nonempty Y] : Centered (post (Y := Y)) 1 := by
  have hb (b : Y → Bool) (y : Y) : |post b y| ≤ 1 :=
    score_bound (I := Empty) (fun z _ => b z) (fun _ => false) y
  refine ⟨hb,fun b => ?_,fun b => ?_⟩
  · simp only [post,expect_sub_distrib,Fintype.expect_const,sub_self]
  refine le_trans ?_ (Fintype.expect_const (ι := Y) _).le
  exact expect_le_expect fun y _ => by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hb b y) 2

/-- Each complete transcript may be given its own test on the output. -/
def Transcript (d : ℕ) (f : Bits I → Y) (ε : ℝ) : Prop :=
  ∀ b : Bits I → Y → Bool, Policy I (Y → Bool) d b →
    |𝔼 x, post (b x) (f x)| ≤ ε

theorem transcript [Nonempty Y] {f : Bits I → Y} (hl : TableLaw f (k+e) δ)
    (hi : Fintype.card I = k+e+d) (ht : 0 ≤ t) (ht' : t ≤ 1) (ha : 0 ≤ a) :
    Transcript (d+e) f (cost (Fintype.card I) k e (2^Fintype.card Y) 1 t a δ) := by
  intro b hb
  have h := table_transfer hl hi post_centered ht ht' ha hb
  rwa [Fintype.card_fun,Fintype.card_bool] at h

theorem secure_transcript {f : Bits I → Y} {ε : ℝ} (hf : Secure d f ε) : Transcript d f ε := by
  intro b hb
  have hr : ∀ y, Reads I d (fun x => b x y) := by
    intro y
    clear hf
    induction hb with
    | stop => exact .stop _ _
    | ask i _ _ _ _ ha hb =>
      simp only [ite_apply]
      exact .ask i _ _ ha hb
  have hh := hf (fun y x => b x y) hr
  unfold gap score at hh
  unfold post
  convert hh using 4

end Exposure
