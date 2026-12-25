module

public import SteklovLean.Realization.Analytic.NeckClosedPoissonDirichlet
public import SteklovLean.Realization.Analytic.NeckFlatHessianBoundaryPoissonMoments
public import SteklovLean.Realization.Analytic.NeckFlatPoissonBlend
public import SteklovLean.Realization.Analytic.NeckHigherBoundaryDensitySpectrum
public import SteklovLean.Realization.Analytic.NeckLocalizedCircleField

@[expose] public section

/-! Exact modal identification of the actual closed-cylinder Poisson solution. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_0e124f6c_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem neckPoissonSuperpositionCLM_moment (S : ℝ) {α : ℝ≥0} (hα1 : (α : ℝ) < 1)
    (d : CircleHolderMeanZeroPair α) (s : Icc (-S) S) (sine : Bool) (n : ℕ) :
    continuousAngularMomentCLM sine (n : ℤ)
      (cylinderCircleSliceAt (sourceToContinuousCLM α (neckPoissonSuperpositionCLM S hα1 d)) s) =
      flatPoissonBlend (n : ℝ) S
        (continuousAngularMomentCLM sine (n : ℤ) (sourceToContinuousCLM α d.1.val))
        (continuousAngularMomentCLM sine (n : ℤ) (sourceToContinuousCLM α d.2.val)) s.val := by
  have he : cylinderCircleSliceAt (sourceToContinuousCLM α (neckPoissonSuperpositionCLM S hα1 d)) s =
      (halfCylinderPoisson (sourceToContinuousCLM α d.1.val)).curry ⟨S+s.val,by change 0 ≤ S+s.val; linarith [s.property.1]⟩+
      (halfCylinderPoisson (sourceToContinuousCLM α d.2.val)).curry ⟨S-s.val,sub_nonneg.mpr s.property.2⟩ := by
    ext θ
    exact neckPoissonSuperpositionCLM_values S hα1 d (s,θ)
  rw [he,map_add,halfCylinderPoisson_continuousMoment,halfCylinderPoisson_continuousMoment]
  unfold flatPoissonBlend
  dsimp only [Subtype.coe_mk]
  rw [show S+s.val=s.val+S by ring]
  simp only [neg_mul]
  ring

theorem neckClosedPoissonDirichletCLM_moment {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0} (hα1 : (α : ℝ) < 1)
    (q : CircleHolderMeanZeroPair α) (s : Icc (-S) S) (sine : Bool) {n : ℕ} (hn : 0 < n) :
    continuousAngularMomentCLM sine (n : ℤ)
      (cylinderCircleSliceAt (sourceToContinuousCLM α (neckClosedPoissonDirichletCLM hS hα1 q)) s) =
      flatBoundaryCorrection (n : ℝ) S
        (continuousAngularMomentCLM sine (n : ℤ) (sourceToContinuousCLM α q.1.val))
        (continuousAngularMomentCLM sine (n : ℤ) (sourceToContinuousCLM α q.2.val)) s.val := by
  rw [neckClosedPoissonDirichletCLM]
  change continuousAngularMomentCLM sine (n : ℤ)
    (cylinderCircleSliceAt (sourceToContinuousCLM α (neckPoissonSuperpositionCLM S hα1 (neckBoundaryPoissonInverseCLM hS α q))) s) = _
  rw [neckPoissonSuperpositionCLM_moment]
  let F : CircleHolderMeanZero α → ℝ := fun z => continuousAngularMomentCLM sine (n : ℤ) (sourceToContinuousCLM α z.val)
  have h0 := congrArg F (neckBoundaryPoissonInverse_left_equation hS α q)
  have h1 := congrArg F (neckBoundaryPoissonInverse_right_equation hS α q)
  change continuousAngularMomentCLM sine (n : ℤ) (sourceToContinuousCLM α
    ((neckBoundaryPoissonInverseCLM hS α q).1.val+(neckCrossPoissonCLM hS α (neckBoundaryPoissonInverseCLM hS α q).2).val)) =
    continuousAngularMomentCLM sine (n : ℤ) (sourceToContinuousCLM α q.1.val) at h0
  change continuousAngularMomentCLM sine (n : ℤ) (sourceToContinuousCLM α
    ((neckBoundaryPoissonInverseCLM hS α q).2.val+(neckCrossPoissonCLM hS α (neckBoundaryPoissonInverseCLM hS α q).1).val)) =
    continuousAngularMomentCLM sine (n : ℤ) (sourceToContinuousCLM α q.2.val) at h1
  rw [map_add,map_add,neckCrossPoissonCLM_moment] at h0 h1
  have he : Real.exp (-(2*S))^n = Real.exp (-(2*(n : ℝ)*S)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [he] at h0 h1
  exact flatPoissonBlend_eq_boundaryCorrection (by exact_mod_cast hn) (by linarith) (by linarith [h0])
    (by linarith [h1]) s.val s.property

end Steklov.Realization.Analytic.Neck
