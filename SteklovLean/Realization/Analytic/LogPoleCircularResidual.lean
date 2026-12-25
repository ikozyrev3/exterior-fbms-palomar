module

public import SteklovLean.Realization.Analytic.Holder.CircleC1MeanDecomposition
public import SteklovLean.Realization.Analytic.LogPoleRadialSeed

@[expose] public section

/-! Exact complete angular Holder residual of a logarithmic pole seed.
The harmonic second-order singularity cancels; near the pole the residual
has order r^-1, not r^-2, for bounded drift/potential coefficients. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set
local instance localInstance_e9b99cad_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def logPoleCircularResidualSource {α : ℝ≥0} (r : ℝ)
    (br V : Source (AddCircle (2*Real.pi)) α) : Source (AddCircle (2*Real.pi)) α :=
  (circleConstantHolderSource α (logPoleRadialFlatResidual r)+logPoleRadialFirst r • br)+
    logPoleRadialSeed r • V

theorem logPoleCircularResidualSource_values {α : ℝ≥0} (r : ℝ)
    (br V : Source (AddCircle (2*Real.pi)) α) (θ : AddCircle (2*Real.pi)) :
    values (logPoleCircularResidualSource r br V) θ=logPoleRadialFlatResidual r+
      logPoleRadialFirst r*values br θ+logPoleRadialSeed r*values V θ := rfl

theorem logPoleCircularResidualSource_operator {α : ℝ≥0} {r : ℝ} (hr : 0<r)
    (br bθ V : Source (AddCircle (2*Real.pi)) α) (θ : ℝ) :
    holePolarOperatorValue br bθ V (fun r _ ↦ logPoleRadialSeed r) r θ=
      values (logPoleCircularResidualSource r br V) (θ : AddCircle (2*Real.pi)) := by
  unfold holePolarOperatorValue
  simp only [deriv_const,zero_div,mul_zero,add_zero]
  rw [logPoleRadialSeed_flat_residual hr,(logPoleRadialSeed_hasDerivAt hr).deriv,
    logPoleCircularResidualSource_values]
  ring


theorem abs_log_le_inverse_of_pos_le_one {r : ℝ} (hr : 0<r) (hr1 : r≤1) : |Real.log r|≤1/r := by
  have hlog : Real.log r≤0 := Real.log_nonpos hr.le hr1
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
  rw [Real.log_inv] at h
  rw [abs_of_nonpos hlog,one_div]
  linarith


end Steklov.Realization.Analytic
