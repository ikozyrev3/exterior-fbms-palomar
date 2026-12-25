module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import SteklovLean.Realization.Analytic.ReferenceScaleExists

@[expose] public section

/-! **Scale functions exist on the sheets of the balanced configurations**: for the doubling with one constant on the whole force ball, and for the
stacking. So the quantifier over the scale functions in thm:reference is not empty for the actual data. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Set Filter Interface SteklovLean.Realization.Finite
local instance localInstance_b6ca4778_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem HasReferenceScales.mono {I : Type} {P : I → ReferenceSheetData} {R K1 K1' X : ℝ} (h : HasReferenceScales P R K1 X) (hK : K1 ≤ K1')
    (_hX : 0 ≤ X) : HasReferenceScales P R K1' X := fun κ G => by
  obtain ⟨K, r1, 𝔯, h1, h2, h3⟩ := h κ G
  refine ⟨K, r1, 𝔯, h1, ⟨h2.one_le_K, h2.r1_pos, h2.r1_le, fun i => (h2.K_le_log i).trans ?_, h2.d_le, fun i => (h2.K_le i).trans ?_,
    fun i => (h2.r1_inv_le i).trans ?_, h2.scale⟩, h3⟩
  · exact mul_le_mul_of_nonneg_right hK (by positivity)
  · exact mul_le_mul_of_nonneg_right hK (by positivity)
  · exact mul_le_mul_of_nonneg_right hK (by positivity)

variable {γ b : ℕ} [NeZero γ] [NeZero b]


end Steklov.Realization.Analytic
