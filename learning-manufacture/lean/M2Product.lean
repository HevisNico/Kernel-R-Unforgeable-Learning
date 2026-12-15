module

public import M2Encode

/-! Testing a nonzero tensor functional on four independently selected encoder rows. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Deletion
open Binary Quartic
open scoped BigOperators Classical

variable {n : ℕ} {E : Encoder n}
def entry (E : Encoder n) (i : Fin (2*n)) : Vec n := fun j => E (Pi.single j 1) i

theorem entry_sum (E : Encoder n) (x : Vec n) (i : Fin (2*n)) :
    E x i = ∑ j, entry E i j * x j :=
  Power.expand ((LinearMap.proj i).comp E) x

def hit (v : Trit) : ℝ := if v = 0 then 0 else 1
def density : ℝ := 1/8192

theorem test_row [NeZero n] (codeE : Code E) (x : Vec n) (f : Vec n → Trit)
    (add : ∀ a b, f (a+b) = f a + f b) (mul : ∀ r : Trit, ∀ a, f (r • a) = r*f a) :
    density * hit (f x) ≤ 𝔼 i, hit (f (entry E i)) := by
  let L : Vec n →ₗ[Trit] Trit := ⟨⟨f,add⟩,mul⟩
  let w : Vec n := fun j => L (Pi.single j 1)
  by_cases z : f x = 0
  · rw [hit,ite_eq_left z,mul_zero]
    exact Finset.expect_nonneg fun i _ => by unfold hit; split <;> norm_num
  have nz : w ≠ 0 := by
    intro h
    apply z
    change L x = 0
    rw [Power.expand]
    exact Finset.sum_eq_zero fun j _ => mul_eq_zero_of_left (congrFun h j) _
  have ev (i) : f (entry E i) = E w i := by
    change L _ = _
    rw [Power.expand,entry_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have eq : (𝔼 i, hit (f (entry E i))) = (support (E w)).card/(Fintype.card (Fin (2*n)):ℝ) := by
    rw [← frequency]
    refine Finset.expect_congr rfl fun i _ => ?_
    rw [ev]
    by_cases h : E w i = 0 <;> simp [hit,support,h]
  have := NeZero.pos n
  rw [eq,hit,ite_eq_right z,mul_one,density,Fintype.card_fin,
    div_le_div_iff₀ (by norm_num) (by positivity),one_mul,mul_comm _ (8192:ℝ)]
  exact_mod_cast (show 2*n ≤ 8192*(support (E w)).card from codeE w nz)

def outer (a b c d : Vec n) : Tensor (Fin n) Trit :=
  fun t => a t.1 * b t.2.1 * c t.2.2.1 * d t.2.2.2

abbrev TestMap (n : ℕ) := Tensor (Fin n) Trit →ₗ[Trit] Trit
theorem witness (L : TestMap n) (ne : L ≠ 0) :
    ∃ a b c d, L (outer a b c d) ≠ 0 := by
  by_contra! h
  apply ne
  apply LinearMap.ext
  intro x
  change L x = 0
  rw [Power.expand]
  refine Finset.sum_eq_zero ?_
  rintro ⟨i,j,k,l⟩ _
  have e : (Pi.single (i,j,k,l) 1 : Tensor (Fin n) Trit) =
      outer (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) (Pi.single l 1) := by
    funext t
    simp only [outer,Pi.single_apply,Prod.ext_iff]
    split_ifs <;> simp_all
  rw [e,h,zero_mul]

abbrev Addr (n : ℕ) := Quartic.Index (2*n)
def sample (E : Encoder n) (i : Addr n) :=
  outer (entry E i.1) (entry E i.2.1) (entry E i.2.2.1) (entry E i.2.2.2)

theorem test_four [NeZero n] (codeE : Code E) (L : TestMap n) (ne : L ≠ 0) :
    density^4 ≤ 𝔼 i, hit (L (sample E i)) := by
  obtain ⟨a,b,c,d,h⟩ := witness L ne
  have p : 0 ≤ density := by unfold density; norm_num
  let v := entry E
  have u := test_row codeE a (fun x => L (outer x b c d))
  have w (i) := test_row codeE b (fun x => L (outer (v i) x c d))
  have y (i j) := test_row codeE c (fun x => L (outer (v i) (v j) x d))
  have z (i j k) := test_row codeE d (fun x => L (outer (v i) (v j) (v k) x))
  simp only [← Finset.univ_product_univ,Finset.expect_product]
  rw [show density^4 = density*(density*(density*(density*hit (L (outer a b c d))))) by
    rw [hit,ite_eq_right h]; ring]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (u ?_ ?_) p) p) p).trans ?_
  case refine_3 =>
    simp only [Finset.mul_expect]
    refine Finset.expect_le_expect fun i _ => ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (w i ?_ ?_) p) p).trans ?_
    case refine_3 =>
      simp only [Finset.mul_expect]
      refine Finset.expect_le_expect fun j _ => ?_
      refine (mul_le_mul_of_nonneg_left (y i j ?_ ?_) p).trans ?_
      case refine_3 =>
        rw [Finset.mul_expect]
        exact Finset.expect_le_expect fun k _ => z i j k
          (by intros; rw [← map_add]; congr 1; funext; simp [outer,mul_add])
          (by intros; rw [← smul_eq_mul,← map_smul]; congr 1; funext; simp [outer]; ring)
      all_goals intros; first | rw [← map_add] | rw [← smul_eq_mul,← map_smul]
      all_goals congr 1; funext; simp [outer,mul_add,add_mul]
      all_goals ring
    all_goals intros; first | rw [← map_add] | rw [← smul_eq_mul,← map_smul]
    all_goals congr 1; funext; simp [outer,mul_add,add_mul]
    all_goals ring
  all_goals intros; first | rw [← map_add] | rw [← smul_eq_mul,← map_smul]
  all_goals congr 1; funext; simp [outer,add_mul]
  all_goals ring

end ProbeBounds.Time.Deletion
