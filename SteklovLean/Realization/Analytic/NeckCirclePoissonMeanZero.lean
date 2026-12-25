module

public import SteklovLean.Realization.Analytic.Holder.CirclePoissonAngularMoments
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonMinorization
public import SteklovLean.Realization.Analytic.NeckContinuousMoments

@[expose] public section

/-! Genuine complete mean-zero Holder carrier and strict Poisson contraction. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder MeasureTheory
local instance localInstance_d1b74dbb_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def circleHolderMeanCLM (α : ℝ≥0) : Source (AddCircle (2*Real.pi)) α →L[ℝ] ℝ :=
  (continuousAngularMomentCLM false 0).comp (sourceToContinuousCLM α)

theorem circleHolderMeanCLM_apply {α : ℝ≥0} (q : Source (AddCircle (2*Real.pi)) α) :
    circleHolderMeanCLM α q = ∫ θ, values q θ ∂AddCircle.haarAddCircle := by
  change angularMoment (2*Real.pi) (values q) false 0 = _
  simp only [angularMoment,realAngularMode,Bool.false_eq_true,ite_false,circleCosine,fourier_zero,Complex.one_re,one_mul]

def circleHolderMeanZeroSubmodule (α : ℝ≥0) : Submodule ℝ (Source (AddCircle (2*Real.pi)) α) :=
  (circleHolderMeanCLM α).ker

abbrev CircleHolderMeanZero (α : ℝ≥0) := circleHolderMeanZeroSubmodule α

instance circleHolderMeanZeroCompleteSpace (α : ℝ≥0) : CompleteSpace (CircleHolderMeanZero α) :=
  (circleHolderMeanCLM α).isClosed_ker.completeSpace_coe

theorem sourceToContinuous_circlePoissonSourceCLM {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (α : ℝ≥0)
    (q : Source (AddCircle (2*Real.pi)) α) :
    sourceToContinuousCLM α (circlePoissonSourceCLM hr0 hr1 α q) =
      circlePoissonFamily r (sourceToContinuousCLM α q) := by
  ext θ
  rw [circlePoissonFamily_eq hr0 hr1]
  rfl

theorem circleHolderMeanCLM_poisson {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (α : ℝ≥0)
    (q : Source (AddCircle (2*Real.pi)) α) :
    circleHolderMeanCLM α (circlePoissonSourceCLM hr0 hr1 α q) = circleHolderMeanCLM α q := by
  change continuousAngularMomentCLM false 0 (sourceToContinuousCLM α (circlePoissonSourceCLM hr0 hr1 α q)) = _
  rw [sourceToContinuous_circlePoissonSourceCLM]
  change angularMoment (2*Real.pi) (circlePoissonFamily r (sourceToContinuousCLM α q)) false (0 : ℤ) =
    angularMoment (2*Real.pi) (sourceToContinuousCLM α q) false (0 : ℤ)
  simpa only [Nat.cast_zero,pow_zero,one_mul] using!
    angularMoment_circlePoissonFamily hr0 hr1 (sourceToContinuousCLM α q) 0 false

theorem circlePoissonSourceCLM_eq_half_residual_of_mean_zero {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ (1 : ℝ)/3) (α : ℝ≥0) (q : Source (AddCircle (2*Real.pi)) α)
    (hq : circleHolderMeanCLM α q = 0) :
    circlePoissonSourceCLM hr0 (show r < 1 by linarith) α q =
      (1/2 : ℝ) • circleKernelAverageSource (circlePoissonResidualKernel hr0 hr1)
        (circlePoissonResidualKernel_nonneg hr0 hr1) (integral_circlePoissonResidualKernel hr0 hr1) q := by
  apply source_ext
  intro x
  have hi : Integrable (fun y => circlePoissonKernel r y*values q (x-y)) AddCircle.haarAddCircle := integrable_circleKernelAverageValue
    (⟨circlePoissonKernel r,continuous_circlePoissonKernel hr0 (by linarith)⟩ : C(AddCircle (2*Real.pi),ℝ)) q x
  have hj : Integrable (fun y => values q (x-y)) AddCircle.haarAddCircle := ((values q).continuous.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
    (μ := AddCircle.haarAddCircle) (HasCompactSupport.of_compactSpace _)
  have hz : (∫ y, values q (x-y) ∂AddCircle.haarAddCircle) = 0 := by
    rw [integral_sub_left_eq_self,← circleHolderMeanCLM_apply,hq]
  have he : (∫ y, (2*circlePoissonKernel r y-1)*values q (x-y) ∂AddCircle.haarAddCircle) =
      2*(∫ y, circlePoissonKernel r y*values q (x-y) ∂AddCircle.haarAddCircle) := by
    calc
      _ = ∫ y, 2*(circlePoissonKernel r y*values q (x-y))-values q (x-y) ∂AddCircle.haarAddCircle := by
        congr 1
        funext y
        ring
      _ = _ := by rw [integral_sub (hi.const_mul 2) hj,integral_const_mul,hz,sub_zero]
  change (∫ y, circlePoissonKernel r y*values q (x-y) ∂AddCircle.haarAddCircle) =
    (1/2 : ℝ)*(∫ y, (2*circlePoissonKernel r y-1)*values q (x-y) ∂AddCircle.haarAddCircle)
  rw [he]
  ring

theorem norm_circlePoissonSourceCLM_mean_zero_le {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ (1 : ℝ)/3) (α : ℝ≥0) (q : Source (AddCircle (2*Real.pi)) α)
    (hq : circleHolderMeanCLM α q = 0) :
    ‖circlePoissonSourceCLM hr0 (show r < 1 by linarith) α q‖ ≤ (1/2 : ℝ)*‖q‖ := by
  rw [circlePoissonSourceCLM_eq_half_residual_of_mean_zero hr0 hr1 α q hq,norm_smul,
    Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
  exact mul_le_mul_of_nonneg_left (norm_circleKernelAverageSource_le _ _ _ q) (by norm_num)

end Steklov.Realization.Analytic.Neck
