module

public import SteklovLean.Realization.Analytic.Holder.CircleOrthogonality
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonModes
public import SteklovLean.Realization.Analytic.Holder.CirclePositiveAverageJet

@[expose] public section

/-! # Contractive Poisson convolution on actual continuous circle functions -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory
local instance localInstance_3dc2eb06_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def circleKernelConvolutionLinear (K : C(AddCircle (2 * Real.pi), ℝ)) :
    C(AddCircle (2 * Real.pi), ℝ) →ₗ[ℝ] C(AddCircle (2 * Real.pi), ℝ) where
  toFun := circleKernelConvolutionMap K
  map_add' F G := by
    ext x
    change (∫ y, K y * (F (x - y) + G (x - y)) ∂AddCircle.haarAddCircle) = _
    simp_rw [mul_add]
    exact integral_add
      ((K.continuous.mul (F.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((K.continuous.mul (G.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  map_smul' c F := by
    ext x
    change (∫ y, K y * (c * F (x - y)) ∂AddCircle.haarAddCircle) = c * ∫ y, K y * F (x - y) ∂AddCircle.haarAddCircle
    simp_rw [show ∀ y, K y * (c * F (x - y)) = c * (K y * F (x - y)) by intro y; ring]
    exact integral_const_mul _ _

def circleKernelConvolutionCLM (K : C(AddCircle (2 * Real.pi), ℝ))
    (hK : ∀ y, 0 ≤ K y) (hmass : (∫ y, K y ∂AddCircle.haarAddCircle) = 1) :
    C(AddCircle (2 * Real.pi), ℝ) →L[ℝ] C(AddCircle (2 * Real.pi), ℝ) :=
  (circleKernelConvolutionLinear K).mkContinuous 1
    (fun F => by simpa only [one_mul] using! norm_circleKernelConvolutionMap_le K F hK hmass)

def circlePoissonContinuousCLM {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    C(AddCircle (2 * Real.pi), ℝ) →L[ℝ] C(AddCircle (2 * Real.pi), ℝ) :=
  circleKernelConvolutionCLM ⟨circlePoissonKernel r, continuous_circlePoissonKernel hr0 hr1⟩
    (circlePoissonKernel_nonneg hr0 hr1) (integral_circlePoissonKernel hr0 hr1)

theorem norm_circlePoissonContinuousCLM_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖circlePoissonContinuousCLM hr0 hr1‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro F
  simpa only [one_mul] using! norm_circleKernelConvolutionMap_le
    ⟨circlePoissonKernel r, continuous_circlePoissonKernel hr0 hr1⟩ F
    (circlePoissonKernel_nonneg hr0 hr1) (integral_circlePoissonKernel hr0 hr1)

theorem circlePoissonContinuousCLM_mode {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (sine : Bool) (n : ℕ) :
    circlePoissonContinuousCLM hr0 hr1
      ⟨realAngularMode (2 * Real.pi) sine (n : ℤ), by
        cases sine
        · exact continuous_circleCosine _ _
        · exact continuous_circleSine _ _⟩ =
      (r^n) • (⟨realAngularMode (2 * Real.pi) sine (n : ℤ), by
        cases sine
        · exact continuous_circleCosine _ _
        · exact continuous_circleSine _ _⟩ : C(AddCircle (2 * Real.pi), ℝ)) := by
  ext x
  cases sine
  · exact poisson_convolution_cosine hr0 hr1 n x
  · exact poisson_convolution_sine hr0 hr1 n x


theorem circlePoissonContinuousCLM_pair {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) (a b : ℝ) :
    circlePoissonContinuousCLM hr0 hr1
      ⟨realCirclePair (2 * Real.pi) n a b, continuous_realCirclePair (2 * Real.pi) n a b⟩ =
      (r^n) • (⟨realCirclePair (2 * Real.pi) n a b, continuous_realCirclePair (2 * Real.pi) n a b⟩ : C(AddCircle (2 * Real.pi), ℝ)) := by
  let C : C(AddCircle (2 * Real.pi), ℝ) := ⟨realAngularMode (2 * Real.pi) false (n : ℤ), continuous_circleCosine _ _⟩
  let D : C(AddCircle (2 * Real.pi), ℝ) := ⟨realAngularMode (2 * Real.pi) true (n : ℤ), continuous_circleSine _ _⟩
  have he : (⟨realCirclePair (2 * Real.pi) n a b, continuous_realCirclePair (2 * Real.pi) n a b⟩ : C(AddCircle (2 * Real.pi), ℝ)) = a • C + b • D := by ext x; rfl
  have hc : circlePoissonContinuousCLM hr0 hr1 C = (r^n) • C := circlePoissonContinuousCLM_mode hr0 hr1 false n
  have hd : circlePoissonContinuousCLM hr0 hr1 D = (r^n) • D := circlePoissonContinuousCLM_mode hr0 hr1 true n
  rw [he, map_add, map_smul, map_smul, hc, hd, smul_add, smul_comm (r^n) a, smul_comm (r^n) b]

end Steklov.Realization.Analytic.Holder
