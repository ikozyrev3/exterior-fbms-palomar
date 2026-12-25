module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import SteklovLean.HigherCodimensionImmersionCoordinates

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.HigherCodimensionImmersionPullbackMetric
end SteklovLean.HigherCodimensionImmersionPullbackMetric

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal NNReal
namespace SteklovLean.Realization.Finite

theorem smoothTransition_deriv_off_Icc {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) :
    deriv Real.smoothTransition t = 0 := by
  have hh : t < 0 ∨ 1 < t := by simpa only [mem_Icc, not_and_or, not_le] using ht
  rcases hh with hh | hh
  · have he : Real.smoothTransition =ᶠ[𝓝 t] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [isOpen_Iio.mem_nhds hh] with x hx
      exact Real.smoothTransition.zero_of_nonpos hx.le
    rw [he.deriv_eq]
    simp
  · have he : Real.smoothTransition =ᶠ[𝓝 t] (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hh] with x hx
      exact Real.smoothTransition.one_of_one_le hx.le
    rw [he.deriv_eq]
    simp

/-- One fixed smooth transition profile has a DERIVED global derivative bound. -/
theorem smoothTransition_exists_deriv_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, ‖deriv Real.smoothTransition t‖ ≤ C := by
  have hd : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).continuous_deriv (by simp)
  obtain ⟨b, hb⟩ := isCompact_Icc.bddAbove_image (K := Icc (0 : ℝ) 1) hd.norm.continuousOn
  refine ⟨max 1 b, le_max_left _ _, ?_⟩
  intro t
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (hb (mem_image_of_mem _ ht)).trans (le_max_right _ _)
  · rw [smoothTransition_deriv_off_Icc ht, norm_zero]
    exact (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)

/-- Literal smooth radial cutoff; squared radius avoids any issue at its centre. -/
def graphPlanarCutoff (c : ℂ) (r R : ℝ) (z : ℂ) : ℝ :=
  Real.smoothTransition ((R^2-‖z-c‖^2)/(R^2-r^2))

theorem graphPlanarCutoff_contDiff (c : ℂ) (r R : ℝ) :
    ContDiff ℝ ∞ (graphPlanarCutoff c r R) := by
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)).div_const _)


theorem graphPlanarCutoff_one {c z : ℂ} {r R : ℝ} (hr : 0 ≤ r) (hR : r < R)
    (hz : z ∈ Metric.closedBall c r) : graphPlanarCutoff c r R z = 1 := by
  have hd : 0 < R^2-r^2 := by nlinarith
  have hn : ‖z-c‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
  apply Real.smoothTransition.one_of_one_le
  apply (one_le_div hd).2
  nlinarith [norm_nonneg (z-c)]

theorem graphPlanarCutoff_support {c : ℂ} {r R : ℝ} (hr : 0 ≤ r) (hR : r < R) :
    tsupport (graphPlanarCutoff c r R) ⊆ Metric.closedBall c R := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro z hz
  have hp : 0 < (R^2-‖z-c‖^2)/(R^2-r^2) :=
    lt_of_not_ge (fun hh ↦ hz (Real.smoothTransition.zero_of_nonpos hh))
  have hd : 0 < R^2-r^2 := by nlinarith
  have hn : ‖z-c‖ ≤ R := by
    have hh := (div_pos_iff.mp hp).resolve_right (by intro hh; linarith [hh.2])
    nlinarith [norm_nonneg (z-c)]
  simpa only [Metric.mem_closedBall, dist_eq_norm] using hn

theorem graphPlanarCutoff_hasCompactSupport {c : ℂ} {r R : ℝ}
    (hr : 0 ≤ r) (hR : r < R) : HasCompactSupport (graphPlanarCutoff c r R) :=
  (isCompact_closedBall c R).of_isClosed_subset (isClosed_tsupport _)
    (graphPlanarCutoff_support hr hR)

/-- The actual cutoff derivative, not a supplied Lipschitz estimate. -/
theorem graphPlanarCutoff_fderiv (c z : ℂ) (r R : ℝ) :
    fderiv ℝ (graphPlanarCutoff c r R) z =
      deriv Real.smoothTransition ((R^2-‖z-c‖^2)/(R^2-r^2)) •
        ((R^2-r^2)⁻¹ • (-((2 : ℝ) • innerSL ℝ (z-c)))) := by
  have hq := (hasFDerivAt_const (R^2) z).sub
    ((hasStrictFDerivAt_norm_sq (z-c)).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const c))
  have ha := hq.const_mul ((R^2-r^2)⁻¹)
  have ht := (Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).differentiable (by simp)
  have hh := (ht _).hasDerivAt.comp_hasFDerivAt z ha
  change fderiv ℝ (fun w ↦ Real.smoothTransition ((R^2-‖w-c‖^2)/(R^2-r^2))) z = _
  simpa [Function.comp_def, div_eq_mul_inv, mul_comm, two_smul] using! hh.fderiv

/-- Radius-gap control follows from one fixed profile bound, uniformly in
centre and radii. -/
theorem graphPlanarCutoff_exists_uniform_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ c : ℂ, ∀ r R : ℝ, 0 ≤ r → r < R →
      ∀ z : ℂ, ‖fderiv ℝ (graphPlanarCutoff c r R) z‖ ≤ 2*C/(R-r) := by
  obtain ⟨C, hC, hc⟩ := smoothTransition_exists_deriv_bound
  refine ⟨C, hC, ?_⟩
  intro c r R hr hR z
  have hd : 0 < R^2-r^2 := by nlinarith
  have hgap : 0 < R-r := sub_pos.mpr hR
  have hCn : 0 ≤ C := by linarith
  by_cases hz : z ∈ Metric.closedBall c R
  · have hn : ‖z-c‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
    rw [graphPlanarCutoff_fderiv]
    simp only [norm_smul, norm_neg, innerSL_apply_norm, Real.norm_eq_abs,
      abs_inv, abs_of_pos hd, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    calc
      _ ≤ C*((R^2-r^2)⁻¹*(2*R)) := by gcongr; exact hc _
      _ ≤ 2*C/(R-r) := by
        apply (le_div_iff₀ hgap).2
        have hfac : R^2-r^2 = (R-r)*(R+r) := by ring
        have hsum : 0 < R+r := by linarith
        rw [hfac]
        field_simp
        nlinarith
  · have ht : z ∉ tsupport (graphPlanarCutoff c r R) :=
      fun h ↦ hz (graphPlanarCutoff_support hr hR h)
    rw [fderiv_of_notMem_tsupport ℝ ht, norm_zero]
    positivity

def graphDyadicRadius (a δ : ℝ) (n : ℕ) : ℝ := a+δ/(2 : ℝ)^n

theorem graphDyadicRadius_gap (a δ : ℝ) (n : ℕ) :
    graphDyadicRadius a δ n-graphDyadicRadius a δ (n+1) = δ/(2 : ℝ)^(n+1) := by
  unfold graphDyadicRadius
  rw [pow_succ]
  field_simp
  <;> ring

theorem graphDyadicRadius_bounds {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) (n : ℕ) :
    0 ≤ graphDyadicRadius a δ (n+1) ∧
      graphDyadicRadius a δ (n+1) < graphDyadicRadius a δ n ∧
        graphDyadicRadius a δ n ≤ a+δ := by
  have hp : 0 < (2 : ℝ)^n := by positivity
  have hg : 0 < graphDyadicRadius a δ n-graphDyadicRadius a δ (n+1) := by
    rw [graphDyadicRadius_gap]
    positivity
  refine ⟨by unfold graphDyadicRadius; positivity, by linarith, ?_⟩
  unfold graphDyadicRadius
  have hh : (1 : ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have hi : δ/2^n ≤ δ := (div_le_self hδ.le hh)
  linarith

def graphDyadicCutoff (c : ℂ) (a δ : ℝ) (n : ℕ) : ℂ → ℝ :=
  graphPlanarCutoff c (graphDyadicRadius a δ (n+1)) (graphDyadicRadius a δ n)


open Bundle Manifold
open scoped Manifold
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))


end SteklovLean.Realization.Finite


