module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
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
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Analytic.RealPolarCoordinateAlgebra

@[expose] public section

/-! Smooth local inverse polar coordinates based on a rotated complex log.
No global smooth real argument or angle branch is assumed. -/
noncomputable section
open scoped ContDiff
namespace Steklov.Realization.Analytic

def polarComplexBase (r θ : ℝ) : ℂ := (r : ℂ)*Complex.exp ((θ : ℂ)*Complex.I)

def polarLocalLog (r θ : ℝ) (z : ℝ × ℝ) : ℂ :=
  Complex.log (Complex.equivRealProdCLM.symm z/polarComplexBase r θ)

def polarLocalLogCoordinates (r θ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (r*Real.exp (polarLocalLog r θ z).re,θ+(polarLocalLog r θ z).im)

theorem complex_encode_realPolarPoint (r θ : ℝ) :
    Complex.equivRealProdCLM.symm (realPolarPoint r θ)=polarComplexBase r θ := by
  rw [Complex.equivRealProdCLM_symm_apply]
  unfold realPolarPoint polarComplexBase
  rw [Complex.exp_ofReal_mul_I]
  push_cast
  ring

theorem polarComplexBase_ne_zero {r : ℝ} (hr : 0<r) (θ : ℝ) : polarComplexBase r θ≠0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)

theorem polarLocalLogCoordinates_base {r : ℝ} (hr : 0<r) (θ : ℝ) :
    polarLocalLogCoordinates r θ (realPolarPoint r θ)=(r,θ) := by
  simp [polarLocalLogCoordinates,polarLocalLog,complex_encode_realPolarPoint,polarComplexBase_ne_zero hr θ]

theorem polarLocalLogCoordinates_inverse {r : ℝ} (hr : 0<r) (θ : ℝ) (z : ℝ × ℝ)
    (hz : Complex.equivRealProdCLM.symm z≠0) :
    realPolarPoint (polarLocalLogCoordinates r θ z).1 (polarLocalLogCoordinates r θ z).2=z := by
  apply Complex.equivRealProdCLM.symm.injective
  rw [complex_encode_realPolarPoint]
  let L := polarLocalLog r θ z
  have he : (L.re : ℂ)+((θ+L.im : ℝ) : ℂ)*Complex.I=(θ : ℂ)*Complex.I+L := by
    calc
      _ = (θ : ℂ)*Complex.I+((L.re : ℂ)+(L.im : ℂ)*Complex.I) := by push_cast; ring
      _ = _ := by rw [Complex.re_add_im]
  change ((r*Real.exp L.re : ℝ) : ℂ)*Complex.exp (((θ+L.im : ℝ) : ℂ)*Complex.I)=_
  rw [Complex.ofReal_mul,Complex.ofReal_exp,mul_assoc,← Complex.exp_add,he,Complex.exp_add]
  have hlog : Complex.exp L=Complex.equivRealProdCLM.symm z/polarComplexBase r θ :=
    Complex.exp_log (div_ne_zero hz (polarComplexBase_ne_zero hr θ))
  rw [hlog,← mul_assoc]
  change polarComplexBase r θ*(Complex.equivRealProdCLM.symm z/polarComplexBase r θ)=_
  field_simp [polarComplexBase_ne_zero hr θ]

theorem contDiffAt_polarLocalLogCoordinates {r : ℝ} (hr : 0<r) (θ : ℝ) :
    ContDiffAt ℝ 2 (polarLocalLogCoordinates r θ) (realPolarPoint r θ) := by
  have hq : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => Complex.equivRealProdCLM.symm z/polarComplexBase r θ)
      (realPolarPoint r θ) := Complex.equivRealProdCLM.symm.contDiff.contDiffAt.div_const _
  have hslit : Complex.equivRealProdCLM.symm (realPolarPoint r θ)/polarComplexBase r θ∈Complex.slitPlane := by
    rw [complex_encode_realPolarPoint,div_self (polarComplexBase_ne_zero hr θ)]
    exact Complex.one_mem_slitPlane
  have hL : ContDiffAt ℝ 2 (polarLocalLog r θ) (realPolarPoint r θ) :=
    ((Complex.contDiffAt_log hslit).restrict_scalars ℝ).comp (realPolarPoint r θ) hq
  have hRe := Complex.reCLM.contDiff.contDiffAt.comp (realPolarPoint r θ) hL
  have hIm := Complex.imCLM.contDiff.contDiffAt.comp (realPolarPoint r θ) hL
  exact (contDiffAt_const.mul hRe.exp).prodMk (contDiffAt_const.add hIm)

end Steklov.Realization.Analytic
