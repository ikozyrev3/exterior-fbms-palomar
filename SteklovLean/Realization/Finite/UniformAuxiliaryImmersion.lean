module

public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import SteklovLean.Realization.Finite.ArticleExactGlobalAuxiliaryFlow

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# Auxiliary normal graphs: a uniform threshold for the immersion property

For the exact auxiliary normal graph `y ↦ exp_y(u(y) n_A(y))` of a function `u` over an arbitrary exterior surface,

`‖D(graph)T - DF T‖ ≤ C (|u|(1+K)+δ) ‖DF T‖`,

where `K` bounds the shape operator and `δ` the differential of `u` at the point (`uniform_graph_differential`). The
constants are universal, so the graph is immersed at every point at which `|u|(1+K)` and `δ` are below a fixed number
(`uniform_graph_immersion`).
-/

noncomputable section
open Set Filter Metric Topology Function Bundle Manifold
open scoped ContDiff Manifold
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.FreeBoundary
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionInducedMetric
open HigherCodimensionImmersionDifferentialInjective
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

theorem multiplier_one {x : ExteriorAmbient} (hx : 3 ≤ ‖x‖) : Ω x = 1 :=
  articleSectionTwoAuxiliaryAmbientOmegaProfile_eq_one_of_three_le hx

theorem inverse_multiplier_smooth : ContDiff ℝ ∞ (fun x : ExteriorAmbient => (Ω x)⁻¹) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (articleSectionTwoAuxiliaryAmbientOmega_contDiffAt x).inv (articleSectionTwoAuxiliaryAmbientOmega_pos x).ne'

/-- The length of the auxiliary unit normal is at most three on the exterior. -/
theorem inverse_multiplier_le {x : ExteriorAmbient} (hx : 1 ≤ ‖x‖) : (Ω x)⁻¹ ≤ 3 := by
  rcases le_total 3 ‖x‖ with h | h
  · rw [multiplier_one h]; norm_num
  · have := articleSectionTwoAuxiliaryOmegaProfile_ge_inv hx
    rw [← articleSectionTwoAuxiliaryAmbientOmega_eq_sectionTwo_of_exterior hx] at this
    exact (inv_le_of_inv_le₀ (by linarith) this).trans h

theorem inverse_multiplier_derivative :
    ∃ L : ℝ, 0 < L ∧ ∀ x : ExteriorAmbient, ‖fderiv ℝ (fun x : ExteriorAmbient => (Ω x)⁻¹) x‖ ≤ L := by
  obtain ⟨L,hL⟩ := (isCompact_closedBall (0 : ExteriorAmbient) 4).exists_bound_of_continuousOn
    (inverse_multiplier_smooth.continuous_fderiv (by simp)).continuousOn
  refine ⟨max L 1,by positivity,fun x => ?_⟩
  rcases le_total ‖x‖ 4 with h | h
  · exact (hL x (by simpa using h)).trans (le_max_left _ _)
  · have e : (fun x : ExteriorAmbient => (Ω x)⁻¹) =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [continuous_norm.continuousAt.eventually_const_lt (show (3 : ℝ) < ‖x‖ by linarith)] with y hy
      rw [multiplier_one (le_of_lt hy),inv_one]
    rw [e.fderiv_eq,fderiv_fun_const]
    simp

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {F : C2Immersion 3 (M := M) (𝓡∂ 2)}


end SteklovLean.Realization.Finite.FreeBoundary
