module

public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import SteklovLean.Realization.Finite.BridgeRegularTaylor
public import SteklovLean.Realization.Finite.PhysicalRadiusFirstOrder

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Asymptotics
open scoped Topology ContDiff RealInnerProductSpace
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)

/-- Every fixed linear functional sees only a quadratic error when the
actual projected coordinates are replaced by pole chart coordinates. -/
theorem normalized_projection_linear_quadratic (t : ℝ) (L : (ℝ × ℝ) →L[ℝ] ℝ) :
    (fun v : ℝ × ℝ => L (physicalRadiusNormalizedCoordinates t v-v)) =O[𝓝 (0,0)]
      (fun v : ℝ × ℝ => ‖v‖^2) := by
  let f : ℝ × ℝ → ℝ := fun v => L (physicalRadiusNormalizedCoordinates t v-v)
  have hcont : ContDiffAt ℝ 2 f (0,0) := by
    dsimp [f, physicalRadiusNormalizedCoordinates]
    fun_prop
  have hD : HasFDerivAt (fun v : ℝ × ℝ => physicalRadiusNormalizedCoordinates t v-v)
      (ContinuousLinearMap.id ℝ (ℝ × ℝ) - ContinuousLinearMap.id ℝ (ℝ × ℝ)) (0,0) :=
    (physicalRadiusNormalizedCoordinates_hasFDerivAt_zero t).sub (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ × ℝ))
  have hL : HasFDerivAt L L (physicalRadiusNormalizedCoordinates t (0,0) - (0,0)) := L.hasFDerivAt
  have hh := HasFDerivAt.comp (f := fun v : ℝ × ℝ => physicalRadiusNormalizedCoordinates t v-v) (0 : ℝ × ℝ) hL hD
  have hDf : fderiv ℝ f (0,0) = 0 := by
    rw [show ((0,0) : ℝ × ℝ) = 0 from rfl]
    simpa [f, Function.comp_def] using hh.fderiv
  have hzero : f (0,0) = 0 := by
    simp [f, physicalRadiusNormalizedCoordinates]
  have hh := chart_quadratic_taylor hcont
  rw [hzero,hDf] at hh
  simpa only [f, show ((0,0) : ℝ × ℝ) = 0 from rfl, sub_zero, map_sub, ContinuousLinearMap.zero_apply] using hh

end SteklovLean.Realization.Finite.BridgeScale


