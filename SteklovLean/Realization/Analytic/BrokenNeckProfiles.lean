module

public import SteklovLean.Realization.Analytic.NeckFirstBanach
public import SteklovLean.Realization.Analytic.NeckHalfSourceExtension
public import SteklovLean.Realization.Analytic.NeckIntervalFirstModeLift

@[expose] public section

/-!
# Exact first-mode source profiles in the broken neck operator

The projected operator subtracts the normalized core source in the surviving
first angular modes. This file constructs those profiles in the actual
`C^{0,α}` neck source carrier and gives the coefficient-to-source maps. The
full neck has cosine and sine coefficients; a free-boundary half neck retains
only the sine coefficient and uses the article's doubled profile.
-/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Interface Set
local instance localInstance_7f1d177e_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Restrict the normalized full-neck profile to the actual longitudinal
interval as a genuine Hölder source. Boundedness and the Lipschitz constant
come from the proved compactly supported profile and its derivative bound. -/
def articleBrokenFullCoreRadialFunction (χ : ForceProfileCutoff) {S : ℝ} :
    C(Icc (-S) S, ℝ) :=
  ⟨fun t => fullCoreSource χ t.val,
    (continuous_fullCoreSource χ).comp continuous_subtype_val⟩

def articleBrokenFullCoreRadialSource (χ : ForceProfileCutoff) {S : ℝ}
    (α : ℝ≥0) (hα1 : (α : ℝ) ≤ 1) : Source (Icc (-S) S) α :=
  boundedLipschitzHolderSource (X := Icc (-S) S) hα1
    (articleBrokenFullCoreRadialFunction χ)
    (coreValueBound χ) (coreDerivativeBound χ)
    (fun t => by change |fullCoreSource χ t.val| ≤ _; exact coreValueBound_spec χ t.val)
    (coreDerivativeBound_nonneg χ)
    (fun x y => by
      have h := fullCoreSource_sub_le χ (coreDerivativeBound_spec χ) x.val y.val
      simpa [articleBrokenFullCoreRadialFunction, Subtype.dist_eq, Real.dist_eq] using h)

@[simp] theorem articleBrokenFullCoreRadialSource_values (χ : ForceProfileCutoff)
    {S : ℝ} (α : ℝ≥0) (hα1 : (α : ℝ) ≤ 1) (t : Icc (-S) S) :
    values (articleBrokenFullCoreRadialSource (S := S) χ α hα1) t = fullCoreSource χ t.val := rfl

theorem norm_articleBrokenFullCoreRadialSource_le (χ : ForceProfileCutoff)
    {S : ℝ} (α : ℝ≥0) (hα1 : (α : ℝ) ≤ 1) :
    ‖articleBrokenFullCoreRadialSource (S := S) χ α hα1‖ ≤
      max (2 * coreValueBound χ) (coreDerivativeBound χ) := by
  exact norm_boundedLipschitzHolderSource_le (X := Icc (-S) S) hα1
    (articleBrokenFullCoreRadialFunction χ) _ _
    (coreValueBound_nonneg χ)
    (fun t => by change |fullCoreSource χ t.val| ≤ _; exact coreValueBound_spec χ t.val)
    (coreDerivativeBound_nonneg χ) (fun x y => by
      have h := fullCoreSource_sub_le χ (coreDerivativeBound_spec χ) x.val y.val
      simpa [articleBrokenFullCoreRadialFunction, Subtype.dist_eq, Real.dist_eq] using h)

/-- Actual cosine core profile on a full neck, as an element of its cylinder
`C^{0,α}` source carrier. -/
def articleBrokenFullCoreCosineProfile (χ : ForceProfileCutoff) {S : ℝ}
    (α : ℝ≥0) (hα1 : (α : ℝ) ≤ 1) : AngularSource S α :=
  intervalFirstModeSource (S := S) hα1 false (articleBrokenFullCoreRadialSource (S := S) χ α hα1)

/-- Actual sine core profile on a full neck. -/
def articleBrokenFullCoreSineProfile (χ : ForceProfileCutoff) {S : ℝ}
    (α : ℝ≥0) (hα1 : (α : ℝ) ≤ 1) : AngularSource S α :=
  intervalFirstModeSource (S := S) hα1 true (articleBrokenFullCoreRadialSource (S := S) χ α hα1)

@[simp] theorem articleBrokenFullCoreCosineProfile_values (χ : ForceProfileCutoff)
    {S : ℝ} (α : ℝ≥0) (hα1 : (α : ℝ) ≤ 1) (p : AngularCylinder S) :
    values (articleBrokenFullCoreCosineProfile (S := S) χ α hα1) p =
      fullCoreSource χ p.1.val * realAngularMode (2 * Real.pi) false 1 p.2 := by
  simp [articleBrokenFullCoreCosineProfile, intervalFirstModeSource_values]

@[simp] theorem articleBrokenFullCoreSineProfile_values (χ : ForceProfileCutoff)
    {S : ℝ} (α : ℝ≥0) (hα1 : (α : ℝ) ≤ 1) (p : AngularCylinder S) :
    values (articleBrokenFullCoreSineProfile (S := S) χ α hα1) p =
      fullCoreSource χ p.1.val * realAngularMode (2 * Real.pi) true 1 p.2 := by
  simp [articleBrokenFullCoreSineProfile, intervalFirstModeSource_values]

theorem norm_articleBrokenFullCoreCosineProfile_le (χ : ForceProfileCutoff)
    {S : ℝ} (α : ℝ≥0) (hα1 : (α : ℝ) ≤ 1) :
    ‖articleBrokenFullCoreCosineProfile (S := S) χ α hα1‖ ≤
      3 * max (2 * coreValueBound χ) (coreDerivativeBound χ) := by
  exact (norm_intervalFirstModeSource_le hα1 false
    (articleBrokenFullCoreRadialSource (S := S) χ α hα1)).trans
      (mul_le_mul_of_nonneg_left
        (norm_articleBrokenFullCoreRadialSource_le χ α hα1) (by norm_num))

theorem norm_articleBrokenFullCoreSineProfile_le (χ : ForceProfileCutoff)
    {S : ℝ} (α : ℝ≥0) (hα1 : (α : ℝ) ≤ 1) :
    ‖articleBrokenFullCoreSineProfile (S := S) χ α hα1‖ ≤
      3 * max (2 * coreValueBound χ) (coreDerivativeBound χ) := by
  exact (norm_intervalFirstModeSource_le hα1 true
    (articleBrokenFullCoreRadialSource (S := S) χ α hα1)).trans
      (mul_le_mul_of_nonneg_left
        (norm_articleBrokenFullCoreRadialSource_le χ α hα1) (by norm_num))

/-- The full-neck `Ψ` block: two real first-mode coefficients map to the
actual normalized cosine and sine core sources. -/
def articleBrokenFullCoreProfileCLM (χ : ForceProfileCutoff) {S : ℝ}
    (α : ℝ≥0) (hα1 : (α : ℝ) ≤ 1) :
    (ℝ × ℝ) →L[ℝ] AngularSource S α :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
      (articleBrokenFullCoreCosineProfile (S := S) χ α hα1) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
      (articleBrokenFullCoreSineProfile (S := S) χ α hα1)

@[simp] theorem articleBrokenFullCoreProfileCLM_apply (χ : ForceProfileCutoff)
    {S : ℝ} (α : ℝ≥0) (hα1 : (α : ℝ) ≤ 1) (z : ℝ × ℝ) :
    articleBrokenFullCoreProfileCLM (S := S) χ α hα1 z =
      z.1 • articleBrokenFullCoreCosineProfile (S := S) χ α hα1 +
        z.2 • articleBrokenFullCoreSineProfile (S := S) χ α hα1 := by
  simp [articleBrokenFullCoreProfileCLM, ContinuousLinearMap.smulRight_apply]

theorem articleBrokenFullCoreProfileCLM_values (χ : ForceProfileCutoff)
    {S : ℝ} (α : ℝ≥0) (hα1 : (α : ℝ) ≤ 1) (z : ℝ × ℝ)
    (p : AngularCylinder S) :
    values (articleBrokenFullCoreProfileCLM (S := S) χ α hα1 z) p =
      fullCoreSource χ p.1.val * realCirclePair (2 * Real.pi) 1 z.1 z.2 p.2 := by
  rw [articleBrokenFullCoreProfileCLM_apply]
  change z.1 * values (articleBrokenFullCoreCosineProfile χ α hα1) p +
      z.2 * values (articleBrokenFullCoreSineProfile χ α hα1) p = _
  rw [articleBrokenFullCoreCosineProfile_values, articleBrokenFullCoreSineProfile_values]
  simp [realCirclePair, realAngularMode]
  ring

theorem norm_articleBrokenFullCoreProfileCLM_apply_le (χ : ForceProfileCutoff)
    {S : ℝ} (α : ℝ≥0) (hα1 : (α : ℝ) ≤ 1) (z : ℝ × ℝ) :
    ‖articleBrokenFullCoreProfileCLM (S := S) χ α hα1 z‖ ≤
      6 * max (2 * coreValueBound χ) (coreDerivativeBound χ) * ‖z‖ := by
  rw [articleBrokenFullCoreProfileCLM_apply]
  have hc := norm_articleBrokenFullCoreCosineProfile_le (S := S) χ α hα1
  have hs := norm_articleBrokenFullCoreSineProfile_le (S := S) χ α hα1
  have hz₁ : |z.1| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le z
  have hz₂ : |z.2| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le z
  have hC : 0 ≤ 3 * max (2 * coreValueBound χ) (coreDerivativeBound χ) := by
    positivity [coreValueBound_nonneg χ, coreDerivativeBound_nonneg χ]
  calc
    ‖z.1 • articleBrokenFullCoreCosineProfile (S := S) χ α hα1 +
        z.2 • articleBrokenFullCoreSineProfile (S := S) χ α hα1‖ ≤
        |z.1| * ‖articleBrokenFullCoreCosineProfile (S := S) χ α hα1‖ +
        |z.2| * ‖articleBrokenFullCoreSineProfile (S := S) χ α hα1‖ := by
      calc
        _ ≤ ‖z.1 • articleBrokenFullCoreCosineProfile (S := S) χ α hα1‖ +
            ‖z.2 • articleBrokenFullCoreSineProfile (S := S) χ α hα1‖ := norm_add_le _ _
        _ = _ := by simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ |z.1| * (3 * max (2 * coreValueBound χ) (coreDerivativeBound χ)) +
        |z.2| * (3 * max (2 * coreValueBound χ) (coreDerivativeBound χ)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hc (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hs (abs_nonneg _))
    _ ≤ _ := by
      calc
        _ ≤ 3 * max (2 * coreValueBound χ) (coreDerivativeBound χ) * ‖z‖ +
            3 * max (2 * coreValueBound χ) (coreDerivativeBound χ) * ‖z‖ :=
          add_le_add
            (by calc
              |z.1| * (3 * max (2 * coreValueBound χ) (coreDerivativeBound χ)) ≤
                  ‖z‖ * (3 * max (2 * coreValueBound χ) (coreDerivativeBound χ)) :=
                mul_le_mul_of_nonneg_right hz₁ hC
              _ = _ := by ring)
            (by calc
              |z.2| * (3 * max (2 * coreValueBound χ) (coreDerivativeBound χ)) ≤
                  ‖z‖ * (3 * max (2 * coreValueBound χ) (coreDerivativeBound χ)) :=
                mul_le_mul_of_nonneg_right hz₂ hC
              _ = _ := by ring)
        _ = 6 * max (2 * coreValueBound χ) (coreDerivativeBound χ) * ‖z‖ := by ring

/-- Full-cylinder extension of the free-boundary first mode, with the
article's doubled normalized profile `p_H = 2 p_F`. The actual half-neck
map below restricts this source to the half cylinder. -/
def articleBrokenHalfCoreProfileExtensionCLM (χ : ForceProfileCutoff) {S : ℝ}
    (α : ℝ≥0) (hα1 : (α : ℝ) ≤ 1) : ℝ →L[ℝ] AngularSource S α :=
  (2 : ℝ) • ((ContinuousLinearMap.id ℝ ℝ).smulRight
    (articleBrokenFullCoreSineProfile (S := S) χ α hα1))

@[simp] theorem articleBrokenHalfCoreProfileExtensionCLM_apply (χ : ForceProfileCutoff)
    {S : ℝ} (α : ℝ≥0) (hα1 : (α : ℝ) ≤ 1) (z : ℝ) :
    articleBrokenHalfCoreProfileExtensionCLM (S := S) χ α hα1 z =
      (2 * z) • articleBrokenFullCoreSineProfile (S := S) χ α hα1 := by
  simp only [articleBrokenHalfCoreProfileExtensionCLM]
  exact smul_smul 2 z (articleBrokenFullCoreSineProfile (S := S) χ α hα1)

theorem articleBrokenHalfCoreProfileExtensionCLM_values (χ : ForceProfileCutoff)
    {S : ℝ} (α : ℝ≥0) (hα1 : (α : ℝ) ≤ 1) (z : ℝ)
    (p : AngularCylinder S) :
  values (articleBrokenHalfCoreProfileExtensionCLM (S := S) χ α hα1 z) p =
      halfCoreSource χ p.1.val * z * circleSine (2 * Real.pi) 1 p.2 := by
  rw [articleBrokenHalfCoreProfileExtensionCLM_apply]
  change (2 * z) * values (articleBrokenFullCoreSineProfile (S := S) χ α hα1) p = _
  rw [articleBrokenFullCoreSineProfile_values]
  simp [halfCoreSource, realAngularMode, circleSine]
  ring

theorem norm_articleBrokenHalfCoreProfileExtensionCLM_apply_le (χ : ForceProfileCutoff)
    {S : ℝ} (α : ℝ≥0) (hα1 : (α : ℝ) ≤ 1) (z : ℝ) :
    ‖articleBrokenHalfCoreProfileExtensionCLM (S := S) χ α hα1 z‖ ≤
      6 * max (2 * coreValueBound χ) (coreDerivativeBound χ) * ‖z‖ := by
  rw [articleBrokenHalfCoreProfileExtensionCLM_apply]
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hp := norm_articleBrokenFullCoreSineProfile_le (S := S) χ α hα1
  have hC : 0 ≤ 3 * max (2 * coreValueBound χ) (coreDerivativeBound χ) := by
    positivity [coreValueBound_nonneg χ, coreDerivativeBound_nonneg χ]
  calc
    2 * |z| * ‖articleBrokenFullCoreSineProfile (S := S) χ α hα1‖ ≤
        2 * |z| * (3 * max (2 * coreValueBound χ) (coreDerivativeBound χ)) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = 6 * max (2 * coreValueBound χ) (coreDerivativeBound χ) * |z| := by ring
    _ = 6 * max (2 * coreValueBound χ) (coreDerivativeBound χ) * ‖z‖ := by rw [Real.norm_eq_abs]

/-- The free-boundary half-neck retains its actual half-cylinder source
domain. This is the article's doubled normalized first sine profile
`p_H = 2 p_F`, restricted by the bounded geometric inclusion. -/
def articleBrokenHalfCoreProfileCLM (χ : ForceProfileCutoff) {S : ℝ}
    (α : ℝ≥0) (hα1 : (α : ℝ) ≤ 1) : ℝ →L[ℝ] HalfAngularSource S α :=
  (halfNeckSourceRestrictionCLM S α).comp
    (articleBrokenHalfCoreProfileExtensionCLM (S := S) χ α hα1)

@[simp] theorem articleBrokenHalfCoreProfileCLM_apply (χ : ForceProfileCutoff)
    {S : ℝ} (α : ℝ≥0) (hα1 : (α : ℝ) ≤ 1) (z : ℝ) :
    articleBrokenHalfCoreProfileCLM (S := S) χ α hα1 z =
      halfNeckSourceRestrictionCLM S α
        (articleBrokenHalfCoreProfileExtensionCLM (S := S) χ α hα1 z) := rfl

theorem articleBrokenHalfCoreProfileCLM_values (χ : ForceProfileCutoff)
    {S : ℝ} (α : ℝ≥0) (hα1 : (α : ℝ) ≤ 1) (z : ℝ)
    (p : HalfAngularCylinder S) :
    values (articleBrokenHalfCoreProfileCLM (S := S) χ α hα1 z) p =
      halfCoreSource χ p.1.val * z * circleSine (2 * Real.pi) 1 p.2.val := by
  rw [articleBrokenHalfCoreProfileCLM_apply, halfNeckSourceRestrictionCLM_values,
    articleBrokenHalfCoreProfileExtensionCLM_values]
  simp [halfNeckInclusion]

theorem norm_articleBrokenHalfCoreProfileCLM_apply_le (χ : ForceProfileCutoff)
    {S : ℝ} (α : ℝ≥0) (hα1 : (α : ℝ) ≤ 1) (z : ℝ) :
    ‖articleBrokenHalfCoreProfileCLM (S := S) χ α hα1 z‖ ≤
      6 * max (2 * coreValueBound χ) (coreDerivativeBound χ) * ‖z‖ := by
  rw [articleBrokenHalfCoreProfileCLM_apply]
  exact (norm_halfNeckSourceRestriction_apply_le S α _).trans
    (norm_articleBrokenHalfCoreProfileExtensionCLM_apply_le χ α hα1 z)


end Steklov.Realization.Analytic.Neck
