module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.TransferInstance
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.Order.IsLocallyClosed

@[expose] public section

/-! A genuine nonexpanding fold of the quotient circle onto the article's half-angle interval. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Set

abbrev NeckHalfAngle := Icc (-(Real.pi/2)) (Real.pi/2)

def halfCircleLeft : AddCircle (2*Real.pi) := (-(Real.pi/2) : ℝ)

theorem halfCircle_dist_le_pi (θ : AddCircle (2*Real.pi)) : dist θ halfCircleLeft ≤ Real.pi := by
  rw [dist_eq_norm]
  have h := AddCircle.norm_le_half_period (2*Real.pi) (x := θ-halfCircleLeft) (by positivity)
  simpa only [abs_of_pos (by positivity : 0 < 2*Real.pi),mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using h

def halfCircleFold (θ : AddCircle (2*Real.pi)) : NeckHalfAngle :=
  ⟨dist θ halfCircleLeft-Real.pi/2,by constructor <;> linarith [dist_nonneg (x := θ) (y := halfCircleLeft),halfCircle_dist_le_pi θ]⟩

theorem halfCircleFold_lipschitz : LipschitzWith 1 halfCircleFold := by
  apply LipschitzWith.of_dist_le_mul
  intro θ φ
  change |(dist θ halfCircleLeft-Real.pi/2)-(dist φ halfCircleLeft-Real.pi/2)| ≤ (1 : ℝ≥0)*dist θ φ
  simpa only [NNReal.coe_one,one_mul,sub_sub_sub_cancel_right] using abs_dist_sub_le θ φ halfCircleLeft

theorem halfCircleFold_on_interval (x : NeckHalfAngle) : halfCircleFold (x.val : AddCircle (2*Real.pi)) = x := by
  apply Subtype.ext
  change dist (x.val : AddCircle (2*Real.pi)) halfCircleLeft-Real.pi/2 = x.val
  have h : |x.val-(-(Real.pi/2))| ≤ |2*Real.pi|/2 := by
    rw [abs_of_nonneg (by linarith [x.property.1]),abs_of_pos (by positivity : 0 < 2*Real.pi)]
    linarith [x.property.2]
  have hn := (AddCircle.norm_coe_eq_abs_iff (2*Real.pi) (by positivity : 2*Real.pi ≠ 0)).mpr h
  change dist (x.val : AddCircle (2*Real.pi)) ((-(Real.pi/2) : ℝ) : AddCircle (2*Real.pi))-Real.pi/2 = _
  rw [dist_eq_norm,← AddCircle.coe_sub,hn,abs_of_nonneg (by linarith [x.property.1])]
  ring

theorem halfCircleInterval_isometry : Isometry (fun x : NeckHalfAngle => (x.val : AddCircle (2*Real.pi))) := by
  apply Isometry.of_dist_eq
  intro x y
  change dist (x.val : AddCircle (2*Real.pi)) (y.val : AddCircle (2*Real.pi)) = |x.val-y.val|
  rw [dist_eq_norm,← AddCircle.coe_sub]
  apply (AddCircle.norm_coe_eq_abs_iff (2*Real.pi) (by positivity : 2*Real.pi ≠ 0)).mpr
  rw [abs_le,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  constructor <;> linarith [x.property.1,x.property.2,y.property.1,y.property.2]

theorem halfCircleFold_reflection (θ : AddCircle (2*Real.pi)) :
    halfCircleFold ((Real.pi : AddCircle (2*Real.pi))-θ) = halfCircleFold θ := by
  apply Subtype.ext
  change dist ((Real.pi : AddCircle (2*Real.pi))-θ) halfCircleLeft-Real.pi/2 = dist θ halfCircleLeft-Real.pi/2
  have hl : (Real.pi : AddCircle (2*Real.pi))-halfCircleLeft = halfCircleLeft := by
    change (Real.pi : AddCircle (2*Real.pi))-((-(Real.pi/2) : ℝ) : AddCircle (2*Real.pi)) = _
    rw [← AddCircle.coe_sub,show Real.pi-(-(Real.pi/2)) = -(Real.pi/2)+2*Real.pi by ring,AddCircle.coe_add_period]
    rfl
  have hd : dist ((Real.pi : AddCircle (2*Real.pi))-θ) ((Real.pi : AddCircle (2*Real.pi))-halfCircleLeft) = dist θ halfCircleLeft := by
    rw [dist_eq_norm,show (Real.pi : AddCircle (2*Real.pi))-θ-((Real.pi : AddCircle (2*Real.pi))-halfCircleLeft) = -(θ-halfCircleLeft) by abel,norm_neg]
    simpa using! (dist_eq_norm θ halfCircleLeft).symm
  rw [hl] at hd
  rw [hd]

end Steklov.Realization.Analytic.Neck
