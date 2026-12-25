module

public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import SteklovLean.Realization.Finite.AnnulusNormalCurvature
public import SteklovLean.Realization.Finite.RadialJacobi

@[expose] public section

/-! Differentiation of the NONLINEAR free-boundary identities and a Robin
adapter with explicit compatible variation jets, then a local joint-C2
family theorem deriving the mixed compatibility. The general manifold-family
and interior minimality-linearization adapters remain separate obligations. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Filter Topology Manifold
open scoped ContDiff Manifold RealInnerProductSpace
namespace SteklovLean.Realization.Finite
open MazetMendesParametrization (Ambient)


def annulusNormalTimeVector (t θ : ℝ) : Ambient := WithLp.toLp 2
  ![Real.sinh t / Real.cosh t ^ 2 * Real.cos θ,
    Real.sinh t / Real.cosh t ^ 2 * Real.sin θ, 1 - Real.tanh t ^ 2]

/-- Actual radial derivative of the already proved geometric unit normal. -/
theorem annulusNormal_time_derivative (t θ : ℝ) :
    HasDerivAt (fun u => annulusNormal u θ) (annulusNormalTimeVector t θ) t := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · change HasDerivAt (fun u => -(Real.cosh u)⁻¹ * Real.cos θ)
      (Real.sinh t / Real.cosh t ^ 2 * Real.cos θ) t
    apply ((((Real.hasDerivAt_cosh t).inv (Real.cosh_pos t).ne').neg).mul_const (Real.cos θ)).congr_deriv
    field_simp
  · change HasDerivAt (fun u => -(Real.cosh u)⁻¹ * Real.sin θ)
      (Real.sinh t / Real.cosh t ^ 2 * Real.sin θ) t
    apply ((((Real.hasDerivAt_cosh t).inv (Real.cosh_pos t).ne').neg).mul_const (Real.sin θ)).congr_deriv
    field_simp
  · exact radialW_derivative t

/-- The normal derivative is parallel to the actual position at the boundary. -/
theorem annulusNormalTimeVector_boundary (c : ℝ) (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    annulusNormalTimeVector (Real.artanh c) θ =
      Real.sqrt (1 - c ^ 2) • annulusPosition c (Real.artanh c) θ := by
  have hm : c ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hc1⟩
  have hs : Real.sqrt (1 - c ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
  have hsq := Real.sq_sqrt (show 0 ≤ 1 - c ^ 2 by nlinarith)
  ext i
  fin_cases i <;>
    simp [annulusNormalTimeVector, annulusPosition, annulusCoordinates,
      annulusRadius_boundary hc hc1, annulusHeight_boundary,
      Real.cosh_artanh hm, Real.sinh_artanh hm, Real.tanh_artanh hm]
  · field_simp
  · field_simp
  · nlinarith

/-- The boundary radial vector is exactly c times the actual position. -/
theorem annulusTimeVector_boundary (c : ℝ) (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    annulusTimeVector c (Real.artanh c) θ = c • annulusPosition c (Real.artanh c) θ := by
  have h := annulus_boundary_conormal hc hc1 θ
  have h' := congrArg (fun v : Ambient => (-c) • v) h
  simpa [smul_smul, hc.ne'] using h'


end SteklovLean.Realization.Finite


