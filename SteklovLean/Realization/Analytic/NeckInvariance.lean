module

public import SteklovLean.Realization.Analytic.DoublingNeckTransport

@[expose] public section

/-! **What does not change under the change of the length of a neck.** `neckStretch S₀ S` is the identity on the core `|σ| ≤ 1` and takes ends to ends. So the core profiles, the gauges at the waist and the values of a height at the ends
are the same before and after the change. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Metric Function Jets Interface
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_022fb2b1_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

section
variable {S₀ S : ℝ} {k : ℝ → ℝ} (h2 : 2 < S₀) (L : NeckLink S₀ S (neckStretch S₀ S) k)
include h2 L

theorem Neck.NeckLink.stretch_strictMono : StrictMono (neckStretch S₀ S) := by
  have c : Continuous (neckStretch S₀ S) := (neckStretch_contDiff S₀).continuous.comp (continuous_const.prodMk continuous_id)
  rcases c.strictMono_of_inj (LeftInverse.injective L.left) with h | h
  · exact h
  · have := h (zero_lt_one' ℝ)
    rw [neckStretch_core h2 S (by norm_num), neckStretch_core h2 S (by norm_num)] at this
    norm_num at this

theorem Neck.NeckLink.coreSource_stretch (χ : ForceProfileCutoff) (σ : ℝ) : fullCoreSource χ (neckStretch S₀ S σ) = fullCoreSource χ σ := by
  have z {t : ℝ} (ht : t ∉ Ioo (-1 : ℝ) 1) : fullCoreSource χ t = 0 := by
    unfold fullCoreSource
    rw [image_eq_zero_of_notMem_tsupport fun h => ht (χ.tsupport_subset h), zero_mul, zero_div]
  have m := (L.stretch_strictMono h2).monotone
  rcases le_or_gt |σ| 1 with h | h
  · rw [neckStretch_core h2 S h]
  · rw [z (t := σ) fun g => by have := abs_lt.mpr g; linarith]
    apply z
    rcases lt_abs.mp h with h | h
    · have := m h.le
      rw [neckStretch_core h2 S (by norm_num)] at this
      exact fun g => by linarith [g.2]
    · have := m (show σ ≤ -1 by linarith)
      rw [neckStretch_core h2 S (σ := -1) (by norm_num)] at this
      exact fun g => by linarith [g.1]

variable {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)

/-- The profiles of the forces on the full neck. -/
theorem Neck.NeckLink.fullProfile (χ : ForceProfileCutoff) (z : ℝ × ℝ) : L.sourceEquiv hα1 (articleBrokenFullCoreProfileCLM (S := S) χ α hα1 z) = articleBrokenFullCoreProfileCLM (S := S₀) χ α hα1 z :=
  source_ext fun p => by
    rw [L.sourceEquiv_values, articleBrokenFullCoreProfileCLM_values, articleBrokenFullCoreProfileCLM_values]
    exact congrArg (· * _) (L.coreSource_stretch h2 χ p.1.val)

/-- The profiles of the forces on the half neck. -/
theorem Neck.NeckLink.halfProfile (χ : ForceProfileCutoff) (z : ℝ) : L.sourceEquiv hα1 (articleBrokenHalfCoreProfileCLM (S := S) χ α hα1 z) = articleBrokenHalfCoreProfileCLM (S := S₀) χ α hα1 z :=
  source_ext fun p => by
    rw [L.sourceEquiv_values, articleBrokenHalfCoreProfileCLM_apply, articleBrokenHalfCoreProfileCLM_apply, halfNeckSourceRestrictionCLM_values, halfNeckSourceRestrictionCLM_values,
      articleBrokenHalfCoreProfileExtensionCLM_values, articleBrokenHalfCoreProfileExtensionCLM_values]
    exact congrArg (fun t => 2 * t * z * _) (L.coreSource_stretch h2 χ p.1.val)

variable (hS₀ : 0 < S₀) (hS : 0 < S)

theorem Neck.NeckLink.point_waist (θ : AddCircle (2 * Real.pi)) : L.change.point ((⟨0, by linarith, hS₀.le⟩ : Icc (-S₀) S₀), θ) = ((⟨0, by linarith, hS.le⟩ : Icc (-S) S), θ) :=
  Prod.ext (Subtype.ext (neckStretch_core h2 S (by norm_num))) rfl

theorem Neck.NeckLink.point_end (r : Bool) (θ : AddCircle (2 * Real.pi)) : L.change.point (cylinderEndpoint hS₀ r, θ) = (cylinderEndpoint hS r, θ) :=
  Prod.ext (Subtype.ext (endpoint_stretch h2 r hS₀ hS).1) rfl

/-- The gauges of a height on the full neck. -/
theorem Neck.NeckLink.fullGauge (U : NeckC2HolderJet hS.le α) : fullGaugeCLM hS₀ (L.jetEquiv hα1 hS₀ hS U) = fullGaugeCLM hS U := by
  have e : neckSourceAngularSliceCLM α ⟨0, by linarith, hS₀.le⟩ (L.jetEquiv hα1 hS₀ hS U).val.1 = neckSourceAngularSliceCLM α ⟨0, by linarith, hS.le⟩ U.val.1 :=
    ContinuousMap.ext fun θ => congrArg (values U.val.1) (L.point_waist h2 hS₀ hS θ)
  rw [fullGaugeCLM_apply, fullGaugeCLM_apply]
  unfold fullNeckGauge
  rw [e]

/-- The gauge of a height on the half neck. -/
theorem Neck.NeckLink.halfGauge (U : neckAngularInvariantJetSubmodule hS.le α) : halfGaugeCLM hS₀ (L.halfJetEquiv hα1 hS₀ hS U) = halfGaugeCLM hS U := by
  change halfNeckGauge hS₀ (L.halfJetEquiv hα1 hS₀ hS U).val = halfNeckGauge hS U.val
  unfold halfNeckGauge
  refine congrArg _ (intervalIntegral.integral_congr fun θ _ => congrArg (Real.sin θ * ·) ?_)
  exact congrArg (values U.val.val.1) (L.point_waist h2 hS₀ hS _)

/-- The values of a height at the ends of the full neck, with their derivatives in the angle. -/
theorem Neck.NeckLink.fullTrace (r : Bool) (U : NeckC2HolderJet hS.le α) :
    neckC2HeightTraceCLM hS₀.le α (cylinderEndpoint hS₀ r) (L.jetEquiv hα1 hS₀ hS U) = neckC2HeightTraceCLM hS.le α (cylinderEndpoint hS r) U :=
  Subtype.ext (Prod.ext (ContinuousMap.ext fun θ => congrArg (values U.val.1) (L.point_end h2 hS₀ hS r θ))
    (Prod.ext (ContinuousMap.ext fun θ => congrArg (values (neckC2CoordinateCLM S α 2 U.val)) (L.point_end h2 hS₀ hS r θ))
      (source_ext fun θ => congrArg (values (neckC2CoordinateCLM S α 5 U.val)) (L.point_end h2 hS₀ hS r θ))))

/-- The values of a height at the ends of the half neck. -/
theorem Neck.NeckLink.halfTrace (r : Bool) (U : neckAngularInvariantJetSubmodule hS.le α) :
    neckHalfC2HeightTraceCLM hS₀.le α (cylinderEndpoint hS₀ r) (L.halfJetEquiv hα1 hS₀ hS U) = neckHalfC2HeightTraceCLM hS.le α (cylinderEndpoint hS r) U :=
  Subtype.ext (congrArg (halfCircleC2RestrictionCLM α) (L.fullTrace h2 hα1 hS₀ hS r U.val))
end


end Steklov.Realization.Analytic
