module

public import SteklovLean.Realization.Analytic.FilledNativeBoundaryCircle
public import SteklovLean.Realization.Analytic.FilledNativeNeumannReflection
public import SteklovLean.Realization.Analytic.HalfCutEndpointCorrectionTrace

@[expose] public section

/-! The compatible reflected normal field is the actual native radial
derivative on the closed retained semicircle, including both endpoints. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_c1bcd09e_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩
section
variable {d δ R : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1)
    (hδ : 0≤δ) (hδ1 : δ≤1) (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α)
    (hRobin : ∀ θ, filledWeightedEndRobin (filledDoublingC d) δ C U θ=0)
    (t0 : Ici (filledDoublingA d)) (ht0 : t0.val=filledDoublingA d) (θ0 : ℝ)
    (hR : 0<R) (hR1 : R≤1)
local notation "k" => filledDoublingScale d t0.val
local notation "hk" => filledDoublingScale_pos hd0 hd t0.property
local notation "hklo" => le_trans (filledDoublingC_lower hd) (filledDoublingScale_lower hd0 hd t0.property)
local notation "J" => filledNativeCorrectionC2Jet hd0 hd hα1 hδ hδ1 C U
local notation "hB" => filledNativeCorrectionC2Jet_neumann hd0 hd hα1 hδ hδ1 C U hRobin

include hα hRobin ht0 hR

theorem filledBoundaryNativeRadial_hasDerivAt (θ : AddCircle (2*Real.pi))
    (hcos : 0≤circleCosine (2*Real.pi) 1 θ) :
    HasDerivAt (filledNativeCorrectionRadialTrace hd hα1 hδ hδ1 t0 θ0 C U θ)
      (filledUnitCoordinateLift J 0 1 (filledPhysicalRadialCurve k (t0.val,θ0) θ R)*
        (circleCosine (2*Real.pi) 1 θ/k)+
       filledUnitCoordinateLift J 0 2 (filledPhysicalRadialCurve k (t0.val,θ0) θ R)*
        (circleSine (2*Real.pi) 1 θ/k)) R := by
  let curve := filledPhysicalRadialCurve k (t0.val,θ0) θ
  have hp (r : ℝ) (hr : 0≤r) : filledDoublingA d≤(curve r).1 := by
    change filledDoublingA d≤t0.val+r*1*circleCosine (2*Real.pi) 1 θ/k
    rw [mul_one]
    exact ht0.symm.le.trans (le_add_of_nonneg_right (div_nonneg (mul_nonneg hr hcos) (hk).le))
  have he : (fun r => filledReflectedCoordinateLift hα J hB 0 0 (curve r)) =ᶠ[𝓝 R]
      filledNativeCorrectionRadialTrace hd hα1 hδ hδ1 t0 θ0 C U θ := by
    filter_upwards [Ioi_mem_nhds hR] with r hr
    exact filledNativeNeumannReflectedField_restrict hd0 hd hα hα1 hδ hδ1 C U hRobin _ (hp r hr.le)
  have hdJ := (hasFDerivAt_filledReflectedHeight hα J hB 0 (curve R)).comp_hasDerivAt R
    (filledPhysicalRadialCurve_hasDerivAt k (t0.val,θ0) θ R)
  have hv (i : Fin 6) : filledReflectedCoordinateLift hα J hB 0 i (curve R)=
      filledUnitCoordinateLift J 0 i (curve R) := by
    let t : Ici (filledDoublingA d) := ⟨(curve R).1,hp R hR.le⟩
    have hr : halfLineRetraction (filledDoublingA d) (curve R).1=t :=
      Subtype.ext (halfLineRetraction_eq (hp R hR.le))
    unfold filledReflectedCoordinateLift filledUnitCoordinateLift
    rw [hr]
    exact filledNeumannReflectedCoordinates_restrict hα J hB i t _
  apply (hdJ.congr_of_eventuallyEq he.symm).congr_deriv
  simp only [realCoordinateDifferential,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,hv]
  rfl

theorem filledNativeBoundaryCircleNormalJet_actual_deriv (θ : AddCircle (2*Real.pi))
    (hcos : 0≤circleCosine (2*Real.pi) 1 θ) :
    values (filledNativeBoundaryCircleNormalJet hd0 hd hα hα1 hδ hδ1 C U hRobin
      hk hklo hR.le hR1 θ0).val.1 θ=
      R*deriv (filledNativeCorrectionRadialTrace hd hα1 hδ hδ1 t0 θ0 C U θ) R := by
  rw [(filledBoundaryNativeRadial_hasDerivAt hd0 hd hα hα1 hδ hδ1 C U hRobin t0 ht0 θ0 hR θ hcos).deriv,
    filledNativeBoundaryCircleNormalJet_reading hd0 hd hα hα1 hδ hδ1 C U hRobin
      hk hklo hR.le hR1 θ0 θ hcos]
  rw [ht0]
  ring

theorem filledHalfLift_normal_error_is_compatible_trace (hαstrict : (α : ℝ)<1)
    (f : CircleC2Jet α) (θ : AddCircle (2*Real.pi))
    (hcos : 0≤circleCosine (2*Real.pi) 1 θ) :
    -R*derivWithin (fun r => filledPeriodizedHomogeneousSeed hd hα1 hδ hδ1 t0 θ0 R f C U
      (filledPhysicalRadialCurve k (t0.val,θ0) θ r)) (Ici R) R-
      values (poissonNormalHolderCLM hα hαstrict f).val.1 θ=
      values (filledNativeBoundaryCircleNormalJet hd0 hd hα hα1 hδ hδ1 C U hRobin
        hk hklo hR.le hR1 θ0).val.1 θ := by
  rw [(halfCut_homogeneous_normal_identity hd0 hd hδ hδ1 t0 ht0 θ0 hR hR1 hα hαstrict f C U θ hcos).2,
    add_sub_cancel_left]
  exact (filledNativeBoundaryCircleNormalJet_actual_deriv hd0 hd hα hα1 hδ hδ1 C U hRobin
    t0 ht0 θ0 hR hR1 θ hcos).symm

end
end Steklov.Realization.Analytic
