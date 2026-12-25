module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Extend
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
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Analytic.NeckCoordinateTensorFields

@[expose] public section

/-! Quantitative differences of the four actual Hessian product terms. -/
noncomputable section
namespace Steklov.Realization.Analytic

theorem norm_scalar_smul_difference_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (a b : ℝ) (U V : G) :
    ‖a • U-b • V‖≤|a-b| *‖U‖+|b| *‖U-V‖ := by
  rw [show a • U-b • V=(a-b) • U+b • (U-V) by module]
  exact (norm_add_le _ _).trans_eq (by rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs])

theorem norm_smulRight_difference_le (A B C D : (ℝ×ℝ) →L[ℝ] ℝ) :
    ‖A.smulRight B-C.smulRight D‖≤‖A-C‖*‖B‖+‖C‖*‖B-D‖ := by
  have he : A.smulRight B-C.smulRight D=(A-C).smulRight B+C.smulRight (B-D) := by
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  rw [he]
  exact (norm_add_le _ _).trans_eq (by rw [ContinuousLinearMap.norm_smulRight_apply,ContinuousLinearMap.norm_smulRight_apply])

theorem norm_hessian_product_difference_le (a a' b b' : ℝ)
    (L L' D D' : (ℝ×ℝ) →L[ℝ] ℝ)
    (H H' J J' : (ℝ×ℝ) →L[ℝ] (ℝ×ℝ) →L[ℝ] ℝ) :
    ‖((a • H+L.smulRight D)+(b • J+D.smulRight L))-
      ((a' • H'+L'.smulRight D')+(b' • J'+D'.smulRight L'))‖≤
      (|a-a'| *‖H‖+|a'| *‖H-H'‖)+
      (‖L-L'‖*‖D‖+‖L'‖*‖D-D'‖)+
      (|b-b'| *‖J‖+|b'| *‖J-J'‖)+
      (‖D-D'‖*‖L‖+‖D'‖*‖L-L'‖) := by
  rw [show ((a • H+L.smulRight D)+(b • J+D.smulRight L))-
      ((a' • H'+L'.smulRight D')+(b' • J'+D'.smulRight L'))=
      ((a • H-a' • H')+(L.smulRight D-L'.smulRight D'))+
      ((b • J-b' • J')+(D.smulRight L-D'.smulRight L')) by abel]
  have h := (norm_add_le ((a • H-a' • H')+(L.smulRight D-L'.smulRight D'))
    ((b • J-b' • J')+(D.smulRight L-D'.smulRight L'))).trans
      (add_le_add (norm_add_le _ _) (norm_add_le _ _))
  exact h.trans ((add_le_add (add_le_add (norm_scalar_smul_difference_le a a' H H')
    (norm_smulRight_difference_le L D L' D'))
    (add_le_add (norm_scalar_smul_difference_le b b' J J')
    (norm_smulRight_difference_le D L D' L'))).trans_eq (by ring))

end Steklov.Realization.Analytic
