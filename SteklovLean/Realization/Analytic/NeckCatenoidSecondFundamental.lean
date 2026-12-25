module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.CatenoidHarmonicEndData

@[expose] public section

/-! The unit normal and second fundamental coefficients of the actual
homothetic isothermal catenoid, derived from actual second derivatives. -/
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open SteklovLean.CatenoidHarmonicEndData (dot3 catTangentσ catTangentθ)

def catenoidUnitNormal (σ θ : ℝ) : ℝ × ℝ × ℝ :=
  (-(Real.cos θ)/Real.cosh σ,-(Real.sin θ)/Real.cosh σ,Real.sinh σ/Real.cosh σ)


theorem catenoidUnitNormal_unit (σ θ : ℝ) : dot3 (catenoidUnitNormal σ θ) (catenoidUnitNormal σ θ)=1 := by
  unfold dot3 catenoidUnitNormal
  have hc := (Real.cosh_pos σ).ne'
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq θ,Real.cosh_sq_sub_sinh_sq σ]

theorem catenoidUnitNormal_radial_orthogonal (a σ θ : ℝ) :
    dot3 (catenoidUnitNormal σ θ) (a • catTangentσ σ θ)=0 := by
  simp only [dot3,catenoidUnitNormal,catTangentσ,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  have hc := (Real.cosh_pos σ).ne'
  field_simp
  linear_combination -(a*Real.sinh σ)*(Real.sin_sq_add_cos_sq θ)

theorem catenoidUnitNormal_angular_orthogonal (a σ θ : ℝ) :
    dot3 (catenoidUnitNormal σ θ) (a • catTangentθ σ θ)=0 := by
  simp only [dot3,catenoidUnitNormal,catTangentθ,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

def catenoidSecondRadial (a σ θ : ℝ) : ℝ × ℝ × ℝ :=
  a • (Real.cosh σ*Real.cos θ,Real.cosh σ*Real.sin θ,0)

def catenoidSecondMixed (a σ θ : ℝ) : ℝ × ℝ × ℝ :=
  a • (-(Real.sinh σ)*Real.sin θ,Real.sinh σ*Real.cos θ,0)

def catenoidSecondAngular (a σ θ : ℝ) : ℝ × ℝ × ℝ :=
  a • (-(Real.cosh σ)*Real.cos θ,-(Real.cosh σ)*Real.sin θ,0)

theorem hasDerivAt_catenoidTangent_radial (a σ θ : ℝ) :
    HasDerivAt (fun t => a • catTangentσ t θ) (catenoidSecondRadial a σ θ) σ := by
  have h := ((Real.hasDerivAt_sinh σ).mul_const (Real.cos θ)).prodMk
    (((Real.hasDerivAt_sinh σ).mul_const (Real.sin θ)).prodMk (hasDerivAt_const σ (1 : ℝ)))
  exact HasDerivAt.const_smul a h

theorem hasDerivAt_catenoidTangent_mixed (a σ θ : ℝ) :
    HasDerivAt (fun t => a • catTangentσ σ t) (catenoidSecondMixed a σ θ) θ := by
  have h1 := (Real.hasDerivAt_cos θ).const_mul (Real.sinh σ)
  have h2 := (Real.hasDerivAt_sin θ).const_mul (Real.sinh σ)
  have h := HasDerivAt.const_smul a (h1.prodMk (h2.prodMk (hasDerivAt_const θ (1 : ℝ))))
  simpa only [catTangentσ,catenoidSecondMixed,mul_neg,neg_mul] using! h

theorem hasDerivAt_catenoidAngularTangent_radial (a σ θ : ℝ) :
    HasDerivAt (fun t => a • catTangentθ t θ) (catenoidSecondMixed a σ θ) σ := by
  have h1 := (Real.hasDerivAt_cosh σ).neg.mul_const (Real.sin θ)
  have h2 := (Real.hasDerivAt_cosh σ).mul_const (Real.cos θ)
  have h := HasDerivAt.const_smul a (h1.prodMk (h2.prodMk (hasDerivAt_const σ (0 : ℝ))))
  simpa only [catTangentθ,catenoidSecondMixed] using! h

theorem hasDerivAt_catenoidTangent_angular (a σ θ : ℝ) :
    HasDerivAt (fun t => a • catTangentθ σ t) (catenoidSecondAngular a σ θ) θ := by
  have h1 := (Real.hasDerivAt_sin θ).const_mul (-(Real.cosh σ))
  have h2 := (Real.hasDerivAt_cos θ).const_mul (Real.cosh σ)
  have h := HasDerivAt.const_smul a (h1.prodMk (h2.prodMk (hasDerivAt_const θ (0 : ℝ))))
  simpa only [catTangentθ,catenoidSecondAngular,mul_neg,neg_mul] using! h

/-- Scalar second fundamental coefficients, using the proved unit normal. -/
def catenoidSecondFundamentalCoefficients (a σ θ : ℝ) : ℝ × ℝ × ℝ :=
  (dot3 (catenoidUnitNormal σ θ) (catenoidSecondRadial a σ θ),
    dot3 (catenoidUnitNormal σ θ) (catenoidSecondMixed a σ θ),
    dot3 (catenoidUnitNormal σ θ) (catenoidSecondAngular a σ θ))

theorem catenoidSecondFundamentalCoefficients_eq (a σ θ : ℝ) :
    catenoidSecondFundamentalCoefficients a σ θ=(-a,0,a) := by
  have hc := (Real.cosh_pos σ).ne'
  have ht := Real.sin_sq_add_cos_sq θ
  unfold catenoidSecondFundamentalCoefficients catenoidSecondRadial catenoidSecondMixed catenoidSecondAngular
  simp only [dot3,catenoidUnitNormal,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  apply Prod.ext
  · field_simp
    linear_combination -(a*Real.cosh σ)*ht
  · apply Prod.ext
    · ring
    · field_simp
      linear_combination (a*Real.cosh σ)*ht

end Steklov.Realization.Analytic.Neck
