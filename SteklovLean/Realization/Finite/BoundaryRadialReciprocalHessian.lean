module

public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Finite.ArticleCriticalAnnulusGraphJets
public import SteklovLean.Realization.Finite.BoundaryChartVerticalError

@[expose] public section

noncomputable section
open Set Filter Asymptotics Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
local instance radialReciprocalHessianNorm : NormedAddCommGroup
    ((ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ)) := ContinuousLinearMap.toNormedAddCommGroup


/-- The actual annulus height in the marked spherical chart has a zero
first jet in native displacement coordinates. -/
theorem nativeBoundaryChartHeight_zero_first_jet {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    ContDiffAt ℝ 3 (nativeBoundaryChartHeight c θ) 0 ∧
    nativeBoundaryChartHeight c θ 0 = 0 ∧
    fderiv ℝ (nativeBoundaryChartHeight c θ) 0 = 0 := by
  let b : ℝ × ℝ := (Real.artanh c,θ)
  let F : ℝ × ℝ → ℝ := fun x => (articleAnnulusVerticalParam c θ x).2
  let T : ℝ × ℝ → ℝ × ℝ := fun x => b+x
  have hF : ContDiffAt ℝ 3 F b := ((articleAnnulusVerticalParam_contDiffAt hc hc1 θ).snd).of_le (by simp)
  have hT : ContDiff ℝ 3 T := by dsimp [T]; fun_prop
  have hF0 : F b = 0 := by
    simp [F,b,articleAnnulusVerticalParam,articleAnnulusVerticalCoordinates,
      articleActualAnnulusChart_center hc hc1]
  have hDF : fderiv ℝ F b = 0 := articleAnnulusVerticalParam_height_fderiv_zero hc hc1
  have he : (fun x => F (T x)) = nativeBoundaryChartHeight c θ := by
    funext x
    cases x
    rfl
  have hF' : ContDiffAt ℝ 3 F (T 0) := by simpa [T] using hF
  have hs := hF'.comp 0 hT.contDiffAt
  change ContDiffAt ℝ 3 (fun x => F (T x)) 0 at hs
  rw [he] at hs
  have hderF : HasFDerivAt F (0 : (ℝ × ℝ) →L[ℝ] ℝ) (T 0) := by
    have hh := (hF.differentiableAt (by norm_num)).hasFDerivAt
    simpa [T,hDF] using hh
  have hderT : HasFDerivAt T (ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0 := by
    simpa [T] using (hasFDerivAt_id (0:ℝ × ℝ)).const_add b
  have hd := hderF.comp 0 hderT
  change HasFDerivAt (fun x => F (T x)) _ 0 at hd
  rw [he] at hd
  refine ⟨hs,?_,?_⟩
  · have hh := congrFun he (0:ℝ × ℝ)
    simpa [T,hF0] using hh.symm
  · simpa using hd.fderiv


end SteklovLean.Realization.Finite
