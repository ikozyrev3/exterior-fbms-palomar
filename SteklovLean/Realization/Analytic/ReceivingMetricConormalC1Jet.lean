module

public import SteklovLean.Realization.Analytic.FilledConormalMultiplierC1Jet
public import SteklovLean.Realization.Analytic.Holder.CircleC1MeanDecomposition
public import SteklovLean.Realization.Analytic.Holder.CircleC1Product

@[expose] public section

/-! Actual metric multiplier and signed radius factor on genuine C¹,α jets. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_c8c6a479_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩
section
variable {d S : ℝ} {α : ℝ≥0} (hd0 : FilledRange d) (hd : d≤1/2)
    (t1 : Ici (filledDoublingA d)) (hS : 0≤S) (hS1 : S≤1) (hα1 : (α : ℝ)≤1)

def filledReceivingMetricRatioC1Jet : CircleC1Jet α :=
  circleConstantC1Jet α 1+filledConormalMultiplierDifferenceC1Jet hd0 hd t1 hS hS1 hα1

theorem filledReceivingMetricRatioC1Jet_values (θ1 : ℝ) (θ : AddCircle (2*Real.pi)) :
    values (filledReceivingMetricRatioC1Jet hd0 hd t1 hS hS1 hα1).val.1 θ=
      filledDoublingScale d t1.val/filledDoublingScale d
        (filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val,θ1) θ S).1 := by
  change 1+(filledDoublingScale d t1.val/filledDoublingScale d
    (t1.val+S*circleCosine (2*Real.pi) 1 θ/filledDoublingScale d t1.val)-1)=_
  change _=filledDoublingScale d t1.val/filledDoublingScale d
    (t1.val+(S*1*circleCosine (2*Real.pi) 1 θ)/filledDoublingScale d t1.val)
  rw [mul_one]
  ring

theorem norm_filledReceivingMetricRatioC1Jet_le :
    ‖filledReceivingMetricRatioC1Jet hd0 hd t1 hS hS1 hα1‖≤1+64*(1+2*Real.exp 2)*S := by
  exact (norm_add_le _ _).trans (add_le_add
    (by simpa only [abs_one] using norm_circleConstantC1Jet_le α 1)
    (norm_filledConormalMultiplierDifferenceC1Jet_le hd0 hd t1 hS hS1 hα1))

def filledReceivingMetricConormalC1Jet (J : CircleC1Jet α) : CircleC1Jet α :=
  (-S) • circleC1JetProduct (filledReceivingMetricRatioC1Jet hd0 hd t1 hS hS1 hα1) J

theorem filledReceivingMetricConormalC1Jet_values (J : CircleC1Jet α) (θ1 : ℝ)
    (θ : AddCircle (2*Real.pi)) :
    values (filledReceivingMetricConormalC1Jet hd0 hd t1 hS hS1 hα1 J).val.1 θ=
      -(S*filledDoublingScale d t1.val/filledDoublingScale d
        (filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val,θ1) θ S).1)*values J.val.1 θ := by
  change (-S)*(values (filledReceivingMetricRatioC1Jet hd0 hd t1 hS hS1 hα1).val.1 θ*values J.val.1 θ)=_
  rw [filledReceivingMetricRatioC1Jet_values hd0 hd t1 hS hS1 hα1 θ1]
  ring

theorem norm_filledReceivingMetricConormalC1Jet_le (J : CircleC1Jet α) :
    ‖filledReceivingMetricConormalC1Jet hd0 hd t1 hS hS1 hα1 J‖≤
      (4*S*(1+64*(1+2*Real.exp 2)*S))*‖J‖ := by
  unfold filledReceivingMetricConormalC1Jet
  rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg hS]
  have h := (norm_circleC1JetProduct_le _ J).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (norm_filledReceivingMetricRatioC1Jet_le hd0 hd t1 hS hS1 hα1) (by norm_num)) (norm_nonneg J))
  exact (mul_le_mul_of_nonneg_left h hS).trans_eq (by ring)

theorem filledReceivingMetricConormalC1Jet_actual {u : (ℝ×ℝ)→ℝ} (J : CircleC1Jet α) (θ1 : ℝ)
    (hJ : ∀ θ, values J.val.1 θ=deriv (fun s => u
      (filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val,θ1) θ s)) S)
    (hu : ∀ θ, DifferentiableAt ℝ u
      (filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val,θ1) θ S))
    (θ : AddCircle (2*Real.pi)) :
    values (filledReceivingMetricConormalC1Jet hd0 hd t1 hS hS1 hα1 J).val.1 θ=
      filledPhysicalCutScaledConormalTrace d (filledDoublingScale d t1.val) (t1.val,θ1) θ S u := by
  rw [filledReceivingMetricConormalC1Jet_values hd0 hd t1 hS hS1 hα1 J θ1,hJ]
  have h := (hu θ).comp S
    (filledPhysicalRadialCurve_hasDerivAt _ _ θ S).differentiableAt
  unfold filledPhysicalCutScaledConormalTrace
  have he := h.derivWithin (uniqueDiffWithinAt_Ici S)
  simp only [Function.comp_def] at he
  rw [he]

end
end Steklov.Realization.Analytic
