module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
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
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import SteklovLean.Realization.Analytic.NeckCompatibleCanonicalEquation
public import SteklovLean.Realization.Analytic.NeckHalfNonconstantResponse
public import SteklovLean.Realization.Analytic.NeckHalfParticular

@[expose] public section

/-! Actual first-source equation of the symmetrized half nonconstant solver. -/
noncomputable section
open Set
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Interface
local instance localInstance_44abf63d_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩


theorem neckCompatibleJacobiSlice_neumannProjection {S : ℝ} (hS : 0≤S) {α : ℝ≥0}
    (hα1 : (α : ℝ)≤1) (U : NeckC2HolderJet hS α) (t : Icc (-S) S) (θ : AddCircle (2*Real.pi)) :
    neckCompatibleJacobiSlice (neckAngularNeumannProjectionCLM hS α U) t θ =
      (1/2 : ℝ)*(neckCompatibleJacobiSlice U t θ+
        neckCompatibleJacobiSlice U t ((Real.pi : AddCircle (2*Real.pi))-θ)) :=
  congrArg (fun f : AngularSource S α => values f (t,θ))
    (neckAngularNeumannProjectionCLM_jacobi hS hα1 U)

def halfNonconstantFirstSourceCoefficient (χ : ForceProfileCutoff) (S : ℝ) {α : ℝ≥0}
    (f g : HalfNeumannC2Jet α) : ℝ :=
  nonconstantFirstSourceCoefficient χ S (halfNeumannC2EvenExtensionCLM α f).val
    (halfNeumannC2EvenExtensionCLM α g).val true/2

theorem halfNonconstantCompatibleCLM_coordinate_equation (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold≤S) {α : ℝ≥0} (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f g : HalfNeumannC2Jet α) (p : HalfAngularCylinder S) (hp : p.1.val∈Ioo (-S) S) :
    neckCompatibleJacobiSlice (halfNonconstantCompatibleCLM χ hS hα0 hα1 (f,g)).val
      p.1 (p.2.val : AddCircle (2*Real.pi)) =
      halfCoreSource χ p.1.val*halfNonconstantFirstSourceCoefficient χ S f g*
        circleSine (2*Real.pi) 1 (p.2.val : AddCircle (2*Real.pi)) := by
  let F := halfNeumannC2EvenExtensionCLM α f
  let G := halfNeumannC2EvenExtensionCLM α g
  let U := nonconstantCompatibleCLM χ hS hα0 hα1 (F.val,G.val)
  let θ : AddCircle (2*Real.pi) := (p.2.val : AddCircle (2*Real.pi))
  have h0 := nonconstantCompatibleCLM_coordinate_equation χ hS hα0 hα1 F.val G.val p.1 hp θ
  have h1 := nonconstantCompatibleCLM_coordinate_equation χ hS hα0 hα1 F.val G.val p.1 hp
    ((Real.pi : AddCircle (2*Real.pi))-θ)
  rw [realCircleFirstPair_reflection] at h1
  unfold realCirclePair at h0
  simp only [Nat.cast_one] at h0
  apply sub_eq_zero.mp
  change neckCompatibleJacobiSlice (neckAngularNeumannProjectionCLM _ α U) p.1 θ-
    (2*fullCoreSource χ p.1.val)*(nonconstantFirstSourceCoefficient χ S F.val G.val true/2)*
      circleSine (2*Real.pi) 1 θ = 0 at ⊢
  rw [neckCompatibleJacobiSlice_neumannProjection _ hα1.le]
  exact halfNeck_symmetrized_first_equation (sub_eq_zero.mpr h0) (sub_eq_zero.mpr h1)

end Steklov.Realization.Analytic.Neck
