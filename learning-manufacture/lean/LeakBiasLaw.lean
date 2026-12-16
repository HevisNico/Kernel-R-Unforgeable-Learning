module

public import LeakBiasCube

/-! The space `L²(ρ)` of the product law of nonconstant reads (§split, §bias of consensus.tex).

* `ip` is the inner product `⟨f, h⟩_ρ`, `combo c = Σ_s c_s ψ_s` and `fcoef f s = ⟨f, ψ_s⟩_ρ`;
  every function is the combination of its coefficients (`expand`), and combinations obey
  Parseval (`ip_combo`).
* `avg j` averages over read `j` under its law (the projection `I - Π_j` of the paper) and
  `dif j` is the coefficient of `ψ_j`: `f = avg_j f + ψ_j(z_j) dif_j f`, both parts do not
  depend on `z_j`, and `‖f‖² = ‖avg_j f‖² + ‖dif_j f‖²`. On combinations, `avg_j` keeps the
  terms omitting `j`. -/
@[expose] public section
noncomputable section
namespace Leak.Bias
open Finset Exposure Leak.Vector
open scoped BigOperators Classical

section L2
variable {ι X U : Type} [Fintype ι] [AddCommGroup X] [Module F X] [Fintype X]
  [AddCommGroup U] [Module F U] (S : System ι X U)

/-- The inner product `⟨f, h⟩_ρ = Σ_z ρ(z) f(z) h(z)`. -/
def ip (f h : (ι → F) → ℝ) : ℝ := ∑ z, S.prodLaw z * f z * h z

/-- The combination `Σ_s c_s ψ_s`. -/
def combo (c : Finset ι → ℝ) (z : ι → F) : ℝ := ∑ s, c s * S.psiSet s z

/-- The coefficient `⟨f, ψ_s⟩_ρ`. -/
def fcoef (f : (ι → F) → ℝ) (s : Finset ι) : ℝ := ip S f (S.psiSet s)

theorem ip_comm (f h : (ι → F) → ℝ) : ip S f h = ip S h f :=
  sum_congr rfl fun z _ => by ring

theorem ip_self_nonneg (hS : S.Nonconstant) (f : (ι → F) → ℝ) : 0 ≤ ip S f f :=
  sum_nonneg fun z _ => by
    rw [mul_assoc]
    exact mul_nonneg (prodLaw_nonneg S hS z) (mul_self_nonneg _)

theorem norm2_eq (f : (ι → F) → ℝ) : S.norm2 f = Real.sqrt (ip S f f) := by
  unfold System.norm2 ip
  congr 1
  exact sum_congr rfl fun z _ => by ring

theorem norm2_sq (hS : S.Nonconstant) (f : (ι → F) → ℝ) : S.norm2 f ^ 2 = ip S f f := by
  rw [norm2_eq, Real.sq_sqrt (ip_self_nonneg S hS f)]

/-- Cauchy–Schwarz in `L²(ρ)`. -/
theorem abs_ip_le (hS : S.Nonconstant) (f h : (ι → F) → ℝ) :
    |ip S f h| ≤ Real.sqrt (ip S f f) * Real.sqrt (ip S h h) := by
  have hc := abs_sum_mul_le (fun z => Real.sqrt (S.prodLaw z) * f z)
    (fun z => Real.sqrt (S.prodLaw z) * h z)
  have e : ∀ z, Real.sqrt (S.prodLaw z) * f z * (Real.sqrt (S.prodLaw z) * h z) =
      S.prodLaw z * f z * h z := fun z => by
    have := Real.mul_self_sqrt (prodLaw_nonneg S hS z)
    linear_combination (f z * h z) * this
  have e2 : ∀ (k : (ι → F) → ℝ) z, (Real.sqrt (S.prodLaw z) * k z) ^ 2 =
      S.prodLaw z * k z * k z := fun k z => by
    rw [mul_pow, Real.sq_sqrt (prodLaw_nonneg S hS z)]; ring
  simp only [e, e2] at hc
  exact hc

theorem ip_combo (hS : S.Nonconstant) (c d : Finset ι → ℝ) :
    ip S (combo S c) (combo S d) = ∑ s, c s * d s := by
  unfold ip combo
  have h : ∀ z, S.prodLaw z * (∑ s, c s * S.psiSet s z) * (∑ s', d s' * S.psiSet s' z) =
      ∑ s, ∑ s', c s * d s' * (S.prodLaw z * S.psiSet s z * S.psiSet s' z) := fun z => by
    rw [mul_assoc, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun s' _ => by ring
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  simp_rw [← mul_sum, ortho S hS]
  simp

theorem psiSet_eq_combo (r : Finset ι) (z : ι → F) :
    S.psiSet r z = combo S (fun s => if s = r then 1 else 0) z := by
  simp [combo]

theorem ip_combo_psi (hS : S.Nonconstant) (c : Finset ι → ℝ) (r : Finset ι) :
    ip S (combo S c) (S.psiSet r) = c r := by
  have : S.psiSet r = combo S (fun s => if s = r then 1 else 0) :=
    funext (psiSet_eq_combo S r)
  rw [this, ip_combo S hS]
  simp

/-- Completeness: `f = Σ_s ⟨f, ψ_s⟩_ρ ψ_s`. -/
theorem expand (hS : S.Nonconstant) (f : (ι → F) → ℝ) (z : ι → F) :
    f z = combo S (fcoef S f) z := by
  unfold combo fcoef ip
  have h : ∀ s, (∑ w, S.prodLaw w * f w * S.psiSet s w) * S.psiSet s z =
      ∑ w, f w * (S.prodLaw w * (S.psiSet s w * S.psiSet s z)) := fun s => by
    rw [sum_mul]; exact sum_congr rfl fun w _ => by ring
  simp_rw [h]
  rw [sum_comm]
  simp_rw [← mul_sum, kernel S hS]
  simp

theorem combo_fcoef (hS : S.Nonconstant) (f : (ι → F) → ℝ) : combo S (fcoef S f) = f :=
  funext fun z => (expand S hS f z).symm

theorem ip_self_eq (hS : S.Nonconstant) (f : (ι → F) → ℝ) :
    ip S f f = ∑ s, fcoef S f s ^ 2 := by
  conv_lhs => rw [← combo_fcoef S hS f]
  rw [ip_combo S hS]
  simp_rw [sq]

theorem combo_add (c d : Finset ι → ℝ) (z : ι → F) :
    combo S (fun s => c s + d s) z = combo S c z + combo S d z := by
  simp only [combo, add_mul, sum_add_distrib]

/-! ### Averaging over one read -/

theorem sum_F' (b : F) (f : F → ℝ) : ∑ a, f a = f b + f (b + 1) := by
  rw [sum_F]
  rcases cases_bit b with rfl | rfl
  · simp
  · rw [show (1:F) + 1 = 0 from rfl]; ring

omit [Fintype ι] in
theorem update_add_one (z : ι → F) (j : ι) :
    Function.update z j (z j + 1) = z + Pi.single j 1 := by
  funext k
  by_cases hk : k = j
  · subst hk; simp
  · simp [Function.update_of_ne hk, Pi.single_eq_of_ne hk]

omit [Fintype ι] in
theorem sum_F_update (j : ι) (z : ι → F) (G : (ι → F) → ℝ) :
    ∑ a, G (Function.update z j a) = G z + G (z + Pi.single j 1) := by
  rw [sum_F' (z j), Function.update_eq_self, update_add_one]

omit [Fintype ι] in
theorem sum_update [Fintype ι] (j : ι) (G : (ι → F) → ℝ) :
    ∑ z, ∑ a, G (Function.update z j a) = 2 * ∑ z, G z := by
  simp_rw [sum_F_update, sum_add_distrib]
  have e : ∑ z, G (z + Pi.single j 1) = ∑ z, G z :=
    Fintype.sum_equiv (Equiv.addRight _) _ _ (fun _ => rfl)
  rw [e]
  ring

theorem prodLaw_update (j : ι) (z : ι → F) (a : F) :
    S.prodLaw (Function.update z j a) =
      S.marginal j a * ∏ k ∈ univ.erase j, S.marginal k (z k) := by
  unfold System.prodLaw
  have : ∀ k, S.marginal k (Function.update z j a k) =
      Function.update (fun k => S.marginal k (z k)) j (S.marginal j a) k := fun k =>
    Function.apply_update (fun k b => S.marginal k b) z j a k
  simp_rw [this]
  rw [prod_update_of_mem (mem_univ j), sdiff_singleton_eq_erase]

/-- `h` does not depend on read `j`. -/
def Indep (j : ι) (h : (ι → F) → ℝ) : Prop := ∀ z a, h (Function.update z j a) = h z

/-- Independence under the product law: `E_ρ φ(z_j) h = (E φ(z_j)) E_ρ h` for `h` not
depending on `z_j`. -/
theorem indep_mul (hS : S.Nonconstant) (j : ι) (φ : F → ℝ) (h : (ι → F) → ℝ)
    (hh : Indep j h) :
    ∑ z, S.prodLaw z * φ (z j) * h z =
      (∑ a, S.marginal j a * φ a) * ∑ z, S.prodLaw z * h z := by
  have key : ∀ ψ : F → ℝ, ∑ z, S.prodLaw z * ψ (z j) * h z =
      (∑ a, S.marginal j a * ψ a) *
        (∑ z, (∏ k ∈ univ.erase j, S.marginal k (z k)) * h z) / 2 := by
    intro ψ
    have hh' : ∀ z a, h (Function.update z j a) = h z := hh
    have e := sum_update j (fun z => S.prodLaw z * ψ (z j) * h z)
    simp only [prodLaw_update, Function.update_self, hh'] at e
    have e2 : ∀ z, ∑ a, S.marginal j a * (∏ k ∈ univ.erase j, S.marginal k (z k)) * ψ a * h z
        = (∑ a, S.marginal j a * ψ a) * ((∏ k ∈ univ.erase j, S.marginal k (z k)) * h z) :=
      fun z => by rw [sum_mul]; exact sum_congr rfl fun a _ => by ring
    simp only [e2, ← mul_sum] at e
    linarith
  have h1 := key (fun _ => 1)
  simp only [mul_one, (two_point S (hS j)).1, one_mul] at h1
  rw [key φ, h1]
  ring

variable (j : ι)

/-- `avg_j f(z) = Σ_a ρ_j(a) f(z with z_j = a)`: the projection `I - Π_j`. -/
def avg (f : (ι → F) → ℝ) (z : ι → F) : ℝ :=
  ∑ a, S.marginal j a * f (Function.update z j a)

/-- `dif_j f(z) = Σ_a ρ_j(a) ψ_j(a) f(z with z_j = a)`, so that `Π_j f = ψ_j dif_j f`. -/
def dif (f : (ι → F) → ℝ) (z : ι → F) : ℝ :=
  ∑ a, S.marginal j a * S.psi j a * f (Function.update z j a)

omit [Fintype ι] in
theorem avg_indep (f : (ι → F) → ℝ) : Indep j (avg S j f) := fun z a => by
  simp [avg, Function.update_idem]

omit [Fintype ι] in
theorem dif_indep (f : (ι → F) → ℝ) : Indep j (dif S j f) := fun z a => by
  simp [dif, Function.update_idem]

omit [Fintype ι] in
theorem avg_of_indep (hS : S.Nonconstant) {f : (ι → F) → ℝ} (hf : Indep j f) (z : ι → F) :
    avg S j f z = f z := by
  have hf' : ∀ z a, f (Function.update z j a) = f z := hf
  simp only [avg, hf', ← sum_mul, (two_point S (hS j)).1, one_mul]

omit [Fintype ι] in
/-- The local expansion `f = avg_j f + ψ_j(z_j) dif_j f`. -/
theorem local_expand (hS : S.Nonconstant) (f : (ι → F) → ℝ) (z : ι → F) :
    f z = avg S j f z + S.psi j (z j) * dif S j f z := by
  have h : avg S j f z + S.psi j (z j) * dif S j f z =
      ∑ a, S.marginal j a * (1 + S.psi j a * S.psi j (z j)) * f (Function.update z j a) := by
    unfold avg dif
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by ring
  rw [h]
  simp_rw [(two_point S (hS j)).2.2.2]
  simp

omit [Fintype ι] in
theorem psiSet_update (s : Finset ι) (z : ι → F) (a : F) :
    S.psiSet s (Function.update z j a) =
      if j ∈ s then S.psi j a * S.psiSet (s.erase j) z else S.psiSet s z := by
  unfold System.psiSet
  split_ifs with hj
  · rw [← mul_prod_erase s _ hj, Function.update_self]
    congr 1
    exact prod_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_erase hk)]
  · exact prod_congr rfl fun k hk => by
      rw [Function.update_of_ne (by rintro rfl; exact hj hk)]

omit [Fintype ι] in
theorem avg_psiSet (hS : S.Nonconstant) (s : Finset ι) (z : ι → F) :
    avg S j (S.psiSet s) z = if j ∈ s then 0 else S.psiSet s z := by
  unfold avg
  simp_rw [psiSet_update]
  split_ifs with hj
  · have := (two_point S (hS j)).2.1
    simp_rw [← mul_assoc, ← sum_mul, this, zero_mul]
  · rw [← sum_mul, (two_point S (hS j)).1, one_mul]

theorem avg_combo (hS : S.Nonconstant) (c : Finset ι → ℝ) (z : ι → F) :
    avg S j (combo S c) z = combo S (fun s => if j ∈ s then 0 else c s) z := by
  unfold combo
  have h : avg S j (fun z => ∑ s, c s * S.psiSet s z) z =
      ∑ s, c s * avg S j (S.psiSet s) z := by
    unfold avg
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_congr rfl fun a _ => by ring
  rw [h]
  refine sum_congr rfl fun s _ => ?_
  rw [avg_psiSet S j hS]
  by_cases hj : j ∈ s <;> simp [hj]

/-- `‖G + ψ_j H‖² = ‖G‖² + ‖H‖²` when `G, H` do not depend on `z_j`. -/
theorem ortho_split (hS : S.Nonconstant) {G H : (ι → F) → ℝ} (hG : Indep j G) (hH : Indep j H) :
    ip S (fun z => G z + S.psi j (z j) * H z) (fun z => G z + S.psi j (z j) * H z) =
      ip S G G + ip S H H := by
  obtain ⟨-, h1, h2, -⟩ := two_point S (hS j)
  have hGH : Indep j (fun z => G z * H z) := fun z a => by
    show G _ * H _ = G z * H z
    rw [hG z a, hH z a]
  have hHH : Indep j (fun z => H z * H z) := fun z a => by
    show H _ * H _ = H z * H z
    rw [hH z a]
  have e1 := indep_mul S hS j (S.psi j) _ hGH
  have e2 := indep_mul S hS j (fun a => S.psi j a ^ 2) _ hHH
  rw [h1] at e1
  rw [h2] at e2
  unfold ip
  have : ∀ z, S.prodLaw z * (G z + S.psi j (z j) * H z) * (G z + S.psi j (z j) * H z) =
      S.prodLaw z * G z * G z + 2 * (S.prodLaw z * S.psi j (z j) * (G z * H z)) +
        S.prodLaw z * S.psi j (z j) ^ 2 * (H z * H z) := fun z => by ring
  simp_rw [this, sum_add_distrib, ← mul_sum, e1, e2]
  have : ∀ z, S.prodLaw z * (H z * H z) = S.prodLaw z * H z * H z := fun z => by ring
  simp_rw [this]
  ring

/-- `‖f‖² = ‖avg_j f‖² + ‖dif_j f‖²`. -/
theorem norm_split (hS : S.Nonconstant) (f : (ι → F) → ℝ) :
    ip S f f = ip S (avg S j f) (avg S j f) + ip S (dif S j f) (dif S j f) := by
  rw [← ortho_split S j hS (avg_indep S j f) (dif_indep S j f)]
  have : (fun z => avg S j f z + S.psi j (z j) * dif S j f z) = f :=
    funext fun z => (local_expand S j hS f z).symm
  rw [this]

omit [Fintype ι] in
/-- The local moments `E[z_j ψ_j] = a_j` and `E[z_j ψ_j²] = -β_j`. -/
theorem psi_sign_moments {j : ι} (hT : ∃ y y', S.table j y ≠ S.table j y') :
    (∑ a, S.marginal j a * S.psi j a * sign a = S.spread j) ∧
      ∑ a, S.marginal j a * S.psi j a ^ 2 * sign a = -S.bias j := by
  have hb := bias_sq_lt S hT
  have ha : 0 < S.spread j := Real.sqrt_pos.2 (by linarith)
  have ha2 : S.spread j ^ 2 = 1 - S.bias j ^ 2 := Real.sq_sqrt (by linarith)
  have hm : ∀ a, S.marginal j a = (1 + sign a * S.bias j) / 2 := marginal_eq S j
  have hp : ∀ a, S.psi j a = (sign a - S.bias j) / S.spread j := fun a => rfl
  constructor
  · rw [sum_F, hm, hm, hp, hp]
    simp only [Exposure.sign_zero, Leak.Vector.sign_one]
    field_simp
    linear_combination (-2) * ha2
  · rw [sum_F, hm, hm, hp, hp]
    simp only [Exposure.sign_zero, Leak.Vector.sign_one]
    field_simp
    linear_combination (2 * S.bias j) * ha2

end L2

end Leak.Bias
