module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Analytic.VerticalPeriodizationStrip

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic.Holder
end Steklov.Realization.Analytic.Holder

@[expose] public section

/-! L1 mass on the genuine fundamental strip is controlled by the source
mass, using the actual finite periodization and translation-invariant area. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Holder Set MeasureTheory

theorem complex_domain_shift_integrable {S : Set ℂ} (hS : MeasurableSet S)
    (c : ℂ) (hshift : ∀ z, z+c∈S ↔ z∈S) (f : ℂ → ℝ) (hf : IntegrableOn f S volume) :
    IntegrableOn (fun z => f (z+c)) S volume := by
  classical
  have he : (fun z => S.indicator f (z+c))=S.indicator (fun z => f (z+c)) := by
    funext z
    by_cases hz : z∈S
    · rw [indicator_of_mem hz,indicator_of_mem ((hshift z).mpr hz)]
    · rw [indicator_of_notMem hz,indicator_of_notMem (not_congr (hshift z) |>.mpr hz)]
  have hi := ((integrable_indicator_iff hS).mpr hf).comp_add_right c
  rw [he,integrable_indicator_iff hS] at hi
  exact hi

theorem complex_domain_shift_integral {S : Set ℂ} (hS : MeasurableSet S)
    (c : ℂ) (hshift : ∀ z, z+c∈S ↔ z∈S) (f : ℂ → ℝ) :
    (∫ z in S, f (z+c) ∂volume)=∫ z in S, f z ∂volume := by
  classical
  have he : (fun z => S.indicator f (z+c))=S.indicator (fun z => f (z+c)) := by
    funext z
    by_cases hz : z∈S
    · rw [indicator_of_mem hz,indicator_of_mem ((hshift z).mpr hz)]
    · rw [indicator_of_notMem hz,indicator_of_notMem (not_congr (hshift z) |>.mpr hz)]
  have hi := integral_add_right_eq_self (μ := volume) (S.indicator f) c
  rw [he,integral_indicator hS,integral_indicator hS] at hi
  exact hi

theorem verticalPeriodization_radial_multiplier (L : ℝ) (w f : ℂ → ℝ)
    (hw : ∀ (z : ℂ) (n : ℤ), w (z+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)=w z) (z : ℂ) :
    verticalPeriodization L (fun x => w x*f x) z=w z*verticalPeriodization L f z := by
  unfold verticalPeriodization
  simp_rw [hw]
  exact tsum_mul_left

theorem verticalPeriodization_strip_mass_le {L : ℝ} (hL : 3≤L)
    (f : ℂ → ℝ) (hc : Continuous f) (hf : ∀ z, 4≤‖z‖ → f z=0)
    (S : Set ℂ) (hS : MeasurableSet S)
    (hshift : ∀ (n : ℤ) (z : ℂ), z+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I∈S ↔ z∈S)
    (hi : IntegrableOn (fun z => |f z|) S volume) :
    let D := {z : ℂ | z∈S ∧ 0≤z.im ∧ z.im≤L}
    IntegrableOn (fun z => |verticalPeriodization L f z|) D volume ∧
      (∫ z in D, |verticalPeriodization L f z| ∂volume)≤4*(∫ z in S, |f z| ∂volume) := by
  let D := {z : ℂ | z∈S ∧ 0≤z.im ∧ z.im≤L}
  have hD : MeasurableSet D := hS.inter
    ((measurableSet_le measurable_const Complex.continuous_im.measurable).inter
      (measurableSet_le Complex.continuous_im.measurable measurable_const))
  have hsub : D⊆S := fun z hz => hz.1
  have htermS (n : ℤ) : IntegrableOn
      (fun z => |f (z+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)|) S volume :=
    complex_domain_shift_integrable hS _ (hshift n) _ hi
  have htermD (n : ℤ) := (htermS n).mono_set hsub
  have hsum := integrable_finsetSum (Finset.Icc (-2 : ℤ) 1)
    (fun n _ => htermD n)
  have hpoint (z : ℂ) (hz : z∈D) : |verticalPeriodization L f z|≤
      ∑ n∈Finset.Icc (-2 : ℤ) 1, |f (z+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)| := by
    rw [verticalPeriodization_strip_sum hL f hf z (by linarith [hz.2.1]) (by linarith [hz.2.2])]
    exact Finset.abs_sum_le_sum_abs _ _
  have hp : IntegrableOn (fun z => |verticalPeriodization L f z|) D volume := by
    apply hsum.mono' (continuous_verticalPeriodization (by linarith : 0<L) f hc hf).abs.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hD] with z hz
    rw [Real.norm_eq_abs,abs_abs]
    exact hpoint z hz
  refine ⟨hp,?_⟩
  have hInt := integral_mono_ae hp hsum (by
    filter_upwards [ae_restrict_mem hD] with z hz
    exact hpoint z hz)
  rw [integral_finsetSum _ (fun n _ => htermD n)] at hInt
  have hb (n : ℤ) : (∫ z in D, |f (z+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)| ∂volume)≤
      ∫ z in S, |f z| ∂volume := by
    have hm := setIntegral_mono_set (htermS n)
      (Filter.Eventually.of_forall (fun z => abs_nonneg (f (z+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I))))
      (Filter.Eventually.of_forall hsub)
    rw [complex_domain_shift_integral hS _ (hshift n) (fun z => |f z|)] at hm
    exact hm
  apply hInt.trans
  calc
    _ ≤ ∑ n∈Finset.Icc (-2 : ℤ) 1, (∫ z in S, |f z| ∂volume) :=
      Finset.sum_le_sum (fun n _ => hb n)
    _ = _ := by
      rw [Finset.sum_const,show (Finset.Icc (-2 : ℤ) 1).card=4 by decide]
      simp only [nsmul_eq_mul,Nat.cast_ofNat]

end Steklov.Realization.Analytic
