module

public import SteklovLean.Realization.Analytic.Holder.CirclePoissonJetBoundary
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonWeightedSecond
public import SteklovLean.Realization.Analytic.HolePhysicalPoissonFirstDerivatives

@[expose] public section

/-! Mean-zero decay of the actual complete angular C2,alpha Poisson jet. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory
local instance localInstance_d8ebb118_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem norm_circlePoissonContinuous_meanZero_small {ρ : ℝ} (hρ : 0≤ρ) (hρ1 : ρ≤1/2)
    (F : C(AddCircle (2*Real.pi),ℝ))
    (hF : (∫ θ, F θ ∂AddCircle.haarAddCircle)=0) :
    ‖circlePoissonContinuousCLM hρ (by linarith : ρ<1) F‖≤12*ρ*‖F‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro θ
  have hm : (∫ y, F (θ-y) ∂AddCircle.haarAddCircle)=0 := by
    rw [integral_sub_left_eq_self]
    exact hF
  have h := abs_circlePoisson_meanZero_integral_le hρ hρ1
    ⟨fun y => F (θ-y),F.continuous.comp (continuous_const.sub continuous_id)⟩ hm
    (norm_nonneg F) (fun y => F.norm_coe_le_norm (θ-y))
  exact h

theorem norm_circlePoissonC2Jet_meanZero_le {ρ : ℝ} (hρ : 0≤ρ) (hρ1 : ρ<1)
    {α : ℝ≥0} (hα1 : (α : ℝ)≤1) (f : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0) :
    ‖circlePoissonC2Jet hρ hρ1 f‖≤12*ρ*‖f‖ := by
  by_cases hsmall : ρ≤1/2
  · have hfirst : (∫ θ, f.val.2.1 θ ∂AddCircle.haarAddCircle)=0 := by
      simpa only [circleC2FirstHolderSource_values] using holePoissonFirst_mean_zero hα1 f
    have h0 := norm_circlePoissonContinuous_meanZero_small hρ hsmall f.val.1 hf
    have h1 := norm_circlePoissonContinuous_meanZero_small hρ hsmall f.val.2.1 hfirst
    have he : (circlePoissonC2Jet hρ hρ1 f).val.2.2=circlePoissonSourceCLM hρ hρ1 α f.val.2.2 := by
      apply source_ext
      intro θ
      rfl
    rw [norm_circleC2Jet_eq,circlePoissonC2Jet_value_map,circlePoissonC2Jet_first_map,he]
    apply max_le
    · exact h0.trans (mul_le_mul_of_nonneg_left (norm_fst_le f.val) (by positivity))
    · apply max_le
      · exact h1.trans (mul_le_mul_of_nonneg_left ((norm_fst_le f.val.2).trans (norm_snd_le f.val)) (by positivity))
      · exact (norm_circlePoissonSource_meanZero_small_le hρ hsmall f.val.2.2
          (integral_circleC2Jet_second_zero f)).trans
          (mul_le_mul_of_nonneg_left (circleC2Jet_second_norm_le f) (by positivity))
  · exact (norm_circlePoissonC2Jet_le hρ hρ1 f).trans
      (le_mul_of_one_le_left (norm_nonneg f) (by linarith))

end Steklov.Realization.Analytic.Holder
