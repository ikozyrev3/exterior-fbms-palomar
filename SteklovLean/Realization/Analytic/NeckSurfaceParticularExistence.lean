module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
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
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import SteklovLean.Realization.Analytic.NeckGaugedFullSource

@[expose] public section

/-! Constructive reference-neck particular existence in the actual physical
surface envelopes. The cutoff `ForceProfileCutoff` is an argument. A cutoff is constructed in `Analytic.ForceProfileCutoffExists`. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Interface Set
local instance localInstance_fce03637_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def fullSurfaceParticularData {S : ℝ} {α : ℝ≥0} (q : AngularSource S α) (g : ℝ × ℝ) : NeckSourceGaugeData S α :=
  ((q,g),(0,0))

theorem fullSurfaceParticular_first_gauge (χ : ForceProfileCutoff) {S : ℝ} (hS : 1≤S)
    {α : ℝ≥0} (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (q : AngularSource S α) (g : ℝ × ℝ) (sine : Bool) :
    2*continuousAngularMomentCLM sine 1 (neckSourceAngularSliceCLM α ⟨0,by linarith,by linarith⟩
      (gaugedFullSourceCompatibleCLM χ hS hα0 hα1 (fullSurfaceParticularData q g)).val.1)=
        if sine then g.2 else g.1 := by
  let x := fullSurfaceParticularData q g
  let z : Icc (-S) S := ⟨0,by linarith,by linarith⟩
  let V := gaugedLowSourceCompatibleCLM χ (show 0<S by linarith) hα1.le x
  let F : C(AddCircle (2*Real.pi),ℝ) :=
    ⟨realCirclePair (2*Real.pi) 1 g.1 g.2,continuous_realCirclePair _ _ _ _⟩
  have he : neckSourceAngularSliceCLM α z V.val.1=F := by
    ext θ
    have h := gaugedLowSourceCompatibleCLM_waist χ (show 0<S by linarith) hα1.le x θ
    simpa only [x,fullSurfaceParticularData,add_zero] using! h
  have hm : continuousAngularMomentCLM sine 1 F=(if sine then g.2 else g.1)/2 := by
    have h := realCirclePair_moment (2*Real.pi) 1 1 (by norm_num) (by norm_num) g.1 g.2 sine
    cases sine <;> simpa only [Nat.cast_one,ite_true,Bool.false_eq_true,ite_false] using! h
  have hl := gaugedFullSourceCompatibleCLM_low_moment χ hS hα0 hα1 x z sine ⟨1,by decide⟩
  change 2*continuousAngularMomentCLM sine 1 (neckSourceAngularSliceCLM α z _)=_
  calc
    _ = 2*continuousAngularMomentCLM sine 1 (neckSourceAngularSliceCLM α z V.val.1) :=
      congrArg (fun v : ℝ => 2*v) hl
    _ = _ := by rw [he,hm]; ring


end Steklov.Realization.Analytic.Neck
