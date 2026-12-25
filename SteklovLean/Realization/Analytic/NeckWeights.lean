module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Topology.Order.Filter
public import SteklovLean.Realization.Analytic.NeckActualOperator
public import SteklovLean.Realization.Analytic.NeckStretch

@[expose] public section

/-! **The weights `𝔯²` of the necks after the identification of the lengths** depend continuously on the waist and the length, as elements of the Hölder space of the fixed neck. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Jets Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local instance localInstance_4eff4151_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

section
variable {X : Type*} [MetricSpace X] {α : ℝ≥0} {S : ℝ} {π : X → ℝ}

/-- A function of the length coordinate with bounds of the function and its derivative is an element of the Hölder space. -/
theorem exists_length_source (hα : 0 < α) (hα1 : α ≤ 1) (hπ : ∀ x, π x ∈ Icc (-S) S) (lip : ∀ x y, |π x - π y| ≤ dist x y) {g : ℝ → ℝ} (hg : Differentiable ℝ g) {B : ℝ} (hB : 0 ≤ B) (h0 : ∀ σ ∈ Icc (-S) S, |g σ| ≤ B)
    (h1 : ∀ σ ∈ Icc (-S) S, |deriv g σ| ≤ B) : ∃ u : Source X α, (∀ x, values u x = g (π x)) ∧ ‖u‖ ≤ 4 * B := by
  obtain ⟨u, u1, u2⟩ := exists_source_extension (E := (univ : Set X)) dense_univ hα hα1 (f := fun x => g (π x)) hB (fun x _ => h0 _ (hπ x)) fun x _ y _ hxy => by
    have m := (convex_Icc (-S) S).norm_image_sub_le_of_norm_deriv_le (f := g) (fun σ _ => hg σ) (fun σ hσ => h1 σ hσ) (hπ y) (hπ x)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at m
    refine m.trans (mul_le_mul_of_nonneg_left ((lip x y).trans ?_) hB)
    exact Real.self_le_rpow_of_le_one dist_nonneg (by linarith) (by exact_mod_cast hα1)
  exact ⟨u, fun x => u1 x (mem_univ x), u2⟩

/-- **A smooth function of parameters and the length coordinate** is a continuous family in the Hölder space. -/
theorem exists_length_family (hα : 0 < α) (hα1 : α ≤ 1) (hπ : ∀ x, π x ∈ Icc (-S) S) (lip : ∀ x y, |π x - π y| ≤ dist x y) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : V × ℝ → ℝ} (hG : ContDiff ℝ 1 G) :
    ∃ W : V → Source X α, Continuous W ∧ ∀ v x, values (W v) x = G (v, π x) := by
  have dG (v : V) : Differentiable ℝ fun σ => G (v, σ) := (hG.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero
  have eD (v : V) (σ : ℝ) : deriv (fun σ => G (v, σ)) σ = fderiv ℝ G (v, σ) (0, 1) := by
    have h := (hG.differentiable one_ne_zero (v, σ)).hasFDerivAt.comp_hasDerivAt σ ((hasDerivAt_const σ v).prodMk (hasDerivAt_id σ))
    exact h.deriv
  have cD : Continuous fun y : V × ℝ => fderiv ℝ G y (0, 1) := (hG.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have ex (v : V) : ∃ u : Source X α, ∀ x, values u x = G (v, π x) := by
    obtain ⟨B₁, h1⟩ := (isCompact_Icc (a := -S) (b := S)).exists_bound_of_continuousOn (f := fun σ => G (v, σ)) (dG v).continuous.continuousOn
    obtain ⟨B₂, h2⟩ := (isCompact_Icc (a := -S) (b := S)).exists_bound_of_continuousOn (f := fun σ => fderiv ℝ G (v, σ) (0, 1)) (cD.comp (by fun_prop : Continuous fun σ : ℝ => (v, σ))).continuousOn
    obtain ⟨u, hu, -⟩ := exists_length_source hα hα1 hπ lip (dG v) (B := max 0 (max B₁ B₂)) (le_max_left _ _) (fun σ hσ => (h1 σ hσ).trans ((le_max_left _ _).trans (le_max_right _ _)))
      fun σ hσ => by rw [eD]; exact (h2 σ hσ).trans ((le_max_right _ _).trans (le_max_right _ _))
    exact ⟨u, hu⟩
  choose W hW using ex
  refine ⟨W, continuous_iff_continuousAt.mpr fun v₀ => Metric.tendsto_nhds.mpr fun ε hε => ?_, hW⟩
  have near {H : V × ℝ → ℝ} (cH : Continuous H) : ∀ᶠ v in 𝓝 v₀, ∀ σ ∈ Icc (-S) S, |H (v, σ) - H (v₀, σ)| ≤ ε / 8 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun σ _ => ?_
    have c : Continuous fun y : V × ℝ => |H (y.1, y.2) - H (v₀, y.2)| := by fun_prop
    have z : |H (v₀, σ) - H (v₀, σ)| < ε / 8 := by rw [sub_self, abs_zero]; positivity
    filter_upwards [(c.continuousAt (x := (v₀, σ))).eventually (gt_mem_nhds z)] with y hy using le_of_lt hy
  filter_upwards [near hG.continuous, near cD] with v h1 h2
  obtain ⟨u, u1, u2⟩ := exists_length_source hα hα1 hπ lip ((dG v).sub (dG v₀)) (by positivity : 0 ≤ ε / 8) h1 fun σ hσ => by
    rw [deriv_sub (dG v σ) (dG v₀ σ), eD, eD]; exact h2 σ hσ
  have e : W v - W v₀ = u := source_ext fun x => by
    change values (W v) x - values (W v₀) x = _
    rw [hW, hW, u1]; rfl
  rw [dist_eq_norm, e]
  linarith

/-- The weight `(a cosh h(σ))²`, `h` the identification of the length `S₀` with the length `s`. -/
def neckWeight (S₀ a s σ : ℝ) : ℝ := (a * Real.cosh (neckStretch S₀ s σ)) ^ 2

theorem neckWeight_pos (S₀ : ℝ) {a : ℝ} (ha : 0 < a) (s σ : ℝ) : 0 < neckWeight S₀ a s σ := pow_pos (mul_pos ha (Real.cosh_pos _)) 2

/-- **The weights of the necks are continuous in the waist and the length**, and are invertible in the Hölder space. -/
theorem neck_weights (hα : 0 < α) (hα1 : α ≤ 1) (hπ : ∀ x, π x ∈ Icc (-S) S) (lip : ∀ x y, |π x - π y| ≤ dist x y) (S₀ : ℝ) :
    ∃ W : ℝ × ℝ → Source X α, Continuous W ∧ (∀ v x, values (W v) x = neckWeight S₀ v.1 v.2 (π x)) ∧ ∀ v : ℝ × ℝ, 0 < v.1 → ∃ w' : Source X α, ∀ x, values w' x * values (W v) x = 1 := by
  have sm : ContDiff ℝ 1 fun y : (ℝ × ℝ) × ℝ => neckWeight S₀ y.1.1 y.1.2 y.2 := by
    have h : ContDiff ℝ 1 fun y : (ℝ × ℝ) × ℝ => neckStretch S₀ y.1.2 y.2 :=
      ((neckStretch_contDiff S₀).of_le (WithTop.coe_le_coe.mpr le_top)).comp (g := fun x : ℝ × ℝ => neckStretch S₀ x.1 x.2) (f := fun y : (ℝ × ℝ) × ℝ => (y.1.2, y.2)) (by fun_prop)
    exact ((contDiff_fst.fst).mul (Real.contDiff_cosh.comp h)).pow 2
  obtain ⟨W, cW, hW⟩ := exists_length_family (α := α) hα hα1 hπ lip sm
  refine ⟨W, cW, hW, fun v hv => ?_⟩
  have sm' : ContDiff ℝ 1 fun y : ℝ × ℝ => (neckWeight S₀ v.1 v.2 y.2)⁻¹ :=
    (sm.comp (f := fun y : ℝ × ℝ => (v, y.2)) (by fun_prop)).inv fun y => (neckWeight_pos S₀ hv v.2 y.2).ne'
  obtain ⟨W', -, hW'⟩ := exists_length_family (α := α) hα hα1 hπ lip sm'
  exact ⟨W' 0, fun x => by rw [hW', hW]; exact inv_mul_cancel₀ (neckWeight_pos S₀ hv v.2 _).ne'⟩
end


end Steklov.Realization.Analytic
