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
open Set MeasureTheory
open scoped Topology ContDiff ENNReal NNReal
namespace SteklovLean.Realization.Finite

theorem real_eLpNorm_nat_pow {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (u : α → ℝ) (hu : AEStronglyMeasurable u μ)
    (p : ℝ≥0∞) (m : ℕ) (hm : 0 < m) :
    eLpNorm (fun z ↦ u z^m) p μ = (eLpNorm u (p*m) μ)^m := by
  calc
    _ = eLpNorm (fun z ↦ ‖u z‖^m) p μ := by
      change eLpNorm (u ^ m) p μ = eLpNorm (fun z ↦ ‖u z‖ ^ m) p μ
      apply eLpNorm_congr_norm_ae (hu.pow m) (hu.norm.pow m)
      apply Filter.Eventually.of_forall
      intro z
      simp [norm_pow]
    _ = _ := by
      simpa [Real.rpow_natCast, ENNReal.ofReal_natCast, ENNReal.rpow_natCast] using!
        eLpNorm_norm_rpow (μ := μ) (p := p) u hu (q := (m : ℝ)) (by exact_mod_cast hm)

theorem measure_eLpNorm_two_sq_eq_integral {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] (μ : Measure α) (a : α → E)
    (hmeas : AEStronglyMeasurable a μ)
    (ha : Integrable (fun z ↦ ‖a z‖^2) μ) :
    (eLpNorm a 2 μ)^2 = ENNReal.ofReal (∫ z, ‖a z‖^2 ∂μ) := by
  have hh := eLpNorm_nnreal_pow_eq_lintegral (f := a) (μ := μ)
    (p := (2 : ℝ≥0)) (by norm_num)
  have he : (eLpNorm a 2 μ)^2 = ∫⁻ z, ‖a z‖ₑ^2 ∂μ := by simpa using! hh hmeas
  rw [he, ofReal_integral_eq_lintegral_ofReal ha
    (Filter.Eventually.of_forall (fun z ↦ sq_nonneg ‖a z‖))]
  apply lintegral_congr
  intro z
  simp [ENNReal.ofReal_pow, ofReal_norm]

/-- Exact power-integral conversion for the actual real function and measure. -/
theorem real_power_integral_eq_eLpNorm {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (u : α → ℝ) (hu : AEStronglyMeasurable u μ)
    (m : ℕ) (hm : 0 < m)
    (hi : Integrable (fun z ↦ (u z^m)^2) μ) :
    ENNReal.ofReal (∫ z, (u z^m)^2 ∂μ) =
      (eLpNorm u (2*m) μ)^(2*m) := by
  have he := measure_eLpNorm_two_sq_eq_integral μ (fun z ↦ u z^m)
    ((hu.pow m))
    (by simpa only [Real.norm_eq_abs, sq_abs] using! hi)
  rw [real_eLpNorm_nat_pow μ u hu 2 m hm] at he
  simpa only [Real.norm_eq_abs, sq_abs, ← pow_mul, Nat.mul_comm] using! he.symm

/-- No loss from the actual cutoff on a measurable region where it is one. -/
theorem eLpNorm_inner_le_cutoff {u η : ℂ → ℝ} {A : Set ℂ}
    (hA : MeasurableSet A) (hηA : ∀ z ∈ A, η z = 1) (p : ℝ≥0∞) :
    eLpNorm u p ((volume : Measure ℂ).restrict A) ≤
      eLpNorm (fun z ↦ η z*u z) p volume := by
  have he : u =ᵐ[(volume : Measure ℂ).restrict A] (fun z ↦ η z*u z) := by
    filter_upwards [ae_restrict_mem hA] with z hz
    simp [hηA z hz]
  rw [eLpNorm_congr_ae he]
  exact eLpNorm_restrict_le _ _ _ _

/-- Root extraction remains valid also at zero or infinity. -/
theorem ennreal_nat_power_root_bound {a b c : ℝ≥0∞} (n : ℕ) (hn : 0 < n)
    (h : a^n ≤ c*b^n) : a ≤ c^(1/(n : ℝ))*b := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have hc (x : ℝ≥0∞) : (x^n)^(1/(n : ℝ)) = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    simp [hp.ne']
  have hh := ENNReal.rpow_le_rpow h (show 0 ≤ 1/(n : ℝ) from by positivity)
  rw [hc, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hc] at hh
  exact hh

def graphLpStepFactor (K : Set ℂ) (B L : ℝ) (m : ℕ) : ℝ≥0∞ :=
  (SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℂ) (4/3) : ℝ≥0∞)^2 *
    (volume K)^(1/2 : ℝ) * ENNReal.ofReal ((8*(m : ℝ)^2*B^3+2)*L^2)

open Bundle Manifold
open scoped Manifold
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))


end SteklovLean.Realization.Finite


