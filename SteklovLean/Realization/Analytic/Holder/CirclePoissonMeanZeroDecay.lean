module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Analytic.Holder.CircleDerivativeHolderLift
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonRadialKernel
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonSource

@[expose] public section

/-! Explicit decay in the complete circle Holder norm of the actual
Poisson operator on mean-zero data, including its difference quotient. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory Set
local instance localInstance_cc929d36_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem abs_circlePoissonKernel_sub_one_small {r : ℝ} (hr0 : 0≤r) (hr1 : r≤(1 : ℝ)/2)
    (θ : AddCircle (2*Real.pi)) : |circlePoissonKernel r θ-1|≤12*r := by
  have hD := circlePoissonDenominator_pos hr0 (show r<1 by linarith) θ
  have hcos := abs_circleCosine_le_one (2*Real.pi) 1 θ
  have hlo : (1 : ℝ)/4≤circlePoissonDenominator r θ := by
    unfold circlePoissonDenominator
    have hc := (abs_le.mp hcos).2
    nlinarith
  rw [circlePoissonKernel_rational,div_sub_one (ne_of_gt hD),abs_div,abs_of_pos hD]
  apply (div_le_iff₀ hD).mpr
  have hb : |1-r^2-circlePoissonDenominator r θ|≤3*r := by
    apply abs_le.mpr
    constructor <;> unfold circlePoissonDenominator <;> nlinarith [abs_le.mp hcos]
  exact hb.trans (by nlinarith)

theorem abs_circlePoisson_meanZero_integral_le {r : ℝ} (hr0 : 0≤r) (hr1 : r≤(1 : ℝ)/2)
    (F : C(AddCircle (2*Real.pi),ℝ)) (hmean : (∫ y, F y ∂AddCircle.haarAddCircle)=0)
    {M : ℝ} (hM : 0≤M) (hb : ∀ y, |F y|≤M) :
    |∫ y, circlePoissonKernel r y*F y ∂AddCircle.haarAddCircle|≤12*r*M := by
  have hF := F.continuous.integrable_of_hasCompactSupport (μ := AddCircle.haarAddCircle)
    (HasCompactSupport.of_compactSpace _)
  have hKF := ((continuous_circlePoissonKernel hr0 (show r<1 by linarith)).mul F.continuous).integrable_of_hasCompactSupport
    (μ := AddCircle.haarAddCircle) (HasCompactSupport.of_compactSpace _)
  have he : (∫ y, circlePoissonKernel r y*F y ∂AddCircle.haarAddCircle)=
      ∫ y, (circlePoissonKernel r y-1)*F y ∂AddCircle.haarAddCircle := by
    simp_rw [sub_mul,one_mul]
    have hs := integral_sub hKF hF
    change (∫ y, circlePoissonKernel r y*F y-F y ∂AddCircle.haarAddCircle)=_ at hs
    rw [hs,hmean,sub_zero]
    rfl
  rw [he]
  have h := norm_integral_le_of_norm_le (μ := AddCircle.haarAddCircle)
    (integrable_const (12*r*M)) (Filter.Eventually.of_forall (fun y => by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (abs_circlePoissonKernel_sub_one_small hr0 hr1 y) (hb y) (abs_nonneg _) (by positivity)))
  have hm : (AddCircle.haarAddCircle : Measure (AddCircle (2*Real.pi))).real univ=1 := by simp
  simpa only [Real.norm_eq_abs,integral_const,hm,one_smul] using! h

section
variable {α : ℝ≥0} {r : ℝ} (hr0 : 0≤r) (hr1 : r≤(1 : ℝ)/2)
    (q : Source (AddCircle (2*Real.pi)) α)
    (hmean : (∫ θ, values q θ ∂AddCircle.haarAddCircle)=0)
include hmean

theorem abs_circlePoissonSource_meanZero_small (θ : AddCircle (2*Real.pi)) :
    |values (circlePoissonSourceCLM hr0 (show r<1 by linarith) α q) θ|≤12*r*‖q‖ := by
  apply abs_circlePoisson_meanZero_integral_le hr0 hr1
    ⟨fun y => values q (θ-y),(values q).continuous.comp (continuous_const.sub continuous_id)⟩
  · exact (integral_sub_left_eq_self (fun y => values q y) AddCircle.haarAddCircle θ).trans hmean
  · exact norm_nonneg q
  · intro y
    exact abs_values_le_norm q (θ-y)

theorem circlePoissonSource_meanZero_small_holder (θ φ : AddCircle (2*Real.pi)) :
    |values (circlePoissonSourceCLM hr0 (show r<1 by linarith) α q) θ-
      values (circlePoissonSourceCLM hr0 (show r<1 by linarith) α q) φ|≤
      (12*r*‖q‖)*(dist θ φ)^(α : ℝ) := by
  have hi (θ : AddCircle (2*Real.pi)) := integrable_circleKernelAverageValue
    ⟨circlePoissonKernel r,continuous_circlePoissonKernel hr0 (show r<1 by linarith)⟩ q θ
  simp only [circlePoissonSourceCLM_values]
  have hs := integral_sub (hi θ) (hi φ)
  change (∫ y, circlePoissonKernel r y*values q (θ-y)-circlePoissonKernel r y*values q (φ-y) ∂AddCircle.haarAddCircle)=_ at hs
  simp only [ContinuousMap.coe_mk] at hs
  rw [← hs]
  simp_rw [← mul_sub]
  have hf (θ : AddCircle (2*Real.pi)) : Integrable (fun y => values q (θ-y)) AddCircle.haarAddCircle :=
    ((values q).continuous.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hm : (∫ y, values q (θ-y)-values q (φ-y) ∂AddCircle.haarAddCircle)=0 := by
    rw [integral_sub (hf θ) (hf φ),integral_sub_left_eq_self,integral_sub_left_eq_self,sub_self]
  have h := abs_circlePoisson_meanZero_integral_le hr0 hr1
    ⟨fun y => values q (θ-y)-values q (φ-y),
      ((values q).continuous.comp (continuous_const.sub continuous_id)).sub
        ((values q).continuous.comp (continuous_const.sub continuous_id))⟩ hm
    (M := ‖q‖*(dist θ φ)^(α : ℝ)) (by positivity)
    (fun y => by simpa only [dist_sub_right] using! values_holder_bound q (θ-y) (φ-y))
  exact h.trans_eq (by ring)

theorem norm_circlePoissonSource_meanZero_small_le :
    ‖circlePoissonSourceCLM hr0 (show r<1 by linarith) α q‖≤12*r*‖q‖ := by
  let Q := circlePoissonSourceCLM hr0 (show r<1 by linarith) α q
  have hb : ∀ θ φ, |values Q θ-values Q φ|≤(12*r*‖q‖)*(dist θ φ)^(α : ℝ) :=
    circlePoissonSource_meanZero_small_holder hr0 hr1 q hmean
  have he : Q=ofBounded (values Q) (12*r*‖q‖) hb := by
    apply source_ext
    intro θ
    rfl
  change ‖Q‖≤_
  rw [he]
  apply (norm_ofBounded_le _ (by positivity) hb).trans
  apply max_le _ le_rfl
  exact (BoundedContinuousFunction.norm_le (by positivity)).mpr
    (abs_circlePoissonSource_meanZero_small hr0 hr1 q hmean)
end
end Steklov.Realization.Analytic.Holder
