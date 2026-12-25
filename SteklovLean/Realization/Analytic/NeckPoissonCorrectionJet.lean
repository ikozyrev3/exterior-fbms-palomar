module

public import SteklovLean.Realization.Analytic.NeckCylinderProfileModeHolder
public import SteklovLean.Realization.Analytic.NeckPoissonCorrectionProfiles

@[expose] public section

/-! # All six coordinates of a genuine Jacobi-to-Poisson correction in joint Hölder space -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_b85a242a_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def rightCorrectionProfileMap (k S : ℝ) (j : Fin 3) : C(ℝ, ℝ) :=
  ⟨rightCorrectionProfile k S j,
    continuous_iff_continuousAt.mpr (fun t => (hasDerivAt_rightCorrectionProfile k S j t).continuousAt)⟩

def rightCorrectionProfileSource {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (S : ℝ) {n : ℕ} (hn : 2 ≤ n) (sine : Bool) (j : Fin 3) : Source (AngularCylinder S) α :=
  cylinderProfileModeSource hα1 S hn sine (rightCorrectionProfileMap (n : ℝ) S j)
    (fun t ht => abs_rightCorrectionProfile_le (by exact_mod_cast hn) ht j)
    (fun s t hs ht => rightCorrectionProfile_lipschitz (by exact_mod_cast hn) hs ht j)

@[simp] theorem rightCorrectionProfileSource_values {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (S : ℝ) {n : ℕ} (hn : 2 ≤ n) (sine : Bool) (j : Fin 3) (p : AngularCylinder S) :
    values (rightCorrectionProfileSource hα1 S hn sine j) p =
      rightCorrectionProfile (n : ℝ) S j p.1.val * realAngularMode (2 * Real.pi) sine (n : ℤ) p.2 := rfl

theorem norm_rightCorrectionProfileSource_le {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (S : ℝ) {n : ℕ} (hn : 2 ≤ n) (sine : Bool) (j : Fin 3) :
    ‖rightCorrectionProfileSource hα1 S hn sine j‖ ≤ 36*(n : ℝ)^(α : ℝ) :=
  norm_cylinderProfileModeSource_le hα1 S hn sine _ _ _

def correctionAngularSign (sine : Bool) : ℝ := if sine then 1 else -1

@[simp] theorem abs_correctionAngularSign (sine : Bool) : |correctionAngularSign sine| = 1 := by
  cases sine <;> norm_num [correctionAngularSign]

/-- Order: value, radial first, angular first, radial second, mixed second,
angular second. This is an ambient product; actual derivative adapters are proved below. -/
abbrev NeckC2HolderAmbient (S : ℝ) (α : ℝ≥0) :=
  Source (AngularCylinder S) α × (Source (AngularCylinder S) α ×
  (Source (AngularCylinder S) α × (Source (AngularCylinder S) α ×
  (Source (AngularCylinder S) α × Source (AngularCylinder S) α))))

def rightPoissonCorrectionJetMode {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (S : ℝ) {n : ℕ} (hn : 2 ≤ n) (sine : Bool) : NeckC2HolderAmbient S α :=
  ((1/(n : ℝ)^2) • rightCorrectionProfileSource hα1 S hn sine 0,
   ((1/(n : ℝ)) • rightCorrectionProfileSource hα1 S hn sine 1,
   ((correctionAngularSign sine/(n : ℝ)) • rightCorrectionProfileSource hα1 S hn (!sine) 0,
   (rightCorrectionProfileSource hα1 S hn sine 2,
   (correctionAngularSign sine • rightCorrectionProfileSource hα1 S hn (!sine) 1,
    (-1 : ℝ) • rightCorrectionProfileSource hα1 S hn sine 0)))))

theorem norm_rightPoissonCorrectionJetMode_le {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (S : ℝ) {n : ℕ} (hn : 2 ≤ n) (sine : Bool) :
    ‖rightPoissonCorrectionJetMode hα1 S hn sine‖ ≤ 36*(n : ℝ)^(α : ℝ) := by
  have hk : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hkpos : (0 : ℝ) < (n : ℝ) := by linarith
  have h1 : |1/(n : ℝ)| ≤ 1 := by
    rw [abs_of_pos (by positivity : 0 < 1/(n : ℝ))]
    exact (div_le_one hkpos).mpr (by linarith)
  have h2 : |1/(n : ℝ)^2| ≤ 1 := by
    rw [abs_of_pos (by positivity : 0 < 1/(n : ℝ)^2)]
    exact (div_le_one (sq_pos_of_pos hkpos)).mpr (by nlinarith)
  have hsign : |correctionAngularSign sine/(n : ℝ)| ≤ 1 := by
    rw [abs_div, abs_correctionAngularSign, abs_of_pos hkpos]
    exact (div_le_one hkpos).mpr (by linarith)
  have hm (c : ℝ) (hc : |c| ≤ 1) (phase : Bool) (j : Fin 3) :
      ‖c • rightCorrectionProfileSource hα1 S hn phase j‖ ≤ 36*(n : ℝ)^(α : ℝ) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hc (norm_rightCorrectionProfileSource_le hα1 S hn phase j)
      (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).trans_eq (one_mul _)
  change max ‖_‖ (max ‖_‖ (max ‖_‖ (max ‖_‖ (max ‖_‖ ‖_‖)))) ≤ _
  exact max_le (hm _ h2 sine 0)
    (max_le (hm _ h1 sine 1)
    (max_le (hm _ hsign (!sine) 0)
    (max_le (norm_rightCorrectionProfileSource_le hα1 S hn sine 2)
    (max_le (hm _ (by simp) (!sine) 1) (hm (-1) (by norm_num) sine 0)))))

/-- Every coordinate retains the actual original correction and exact
frequency/sign factors, rather than a regularity field chosen as input. -/
theorem rightPoissonCorrectionJetMode_values {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (S : ℝ) {n : ℕ} (hn : 2 ≤ n) (sine : Bool) (p : AngularCylinder S) :
    let U := rightPoissonCorrectionJetMode hα1 S hn sine
    values U.1 p = modeRightPoissonCorrection (n : ℝ) S p.1.val * realAngularMode (2 * Real.pi) sine (n : ℤ) p.2 ∧
    values U.2.1 p = modeRightPoissonCorrectionFirst (n : ℝ) S p.1.val * realAngularMode (2 * Real.pi) sine (n : ℤ) p.2 ∧
    values U.2.2.1 p = (correctionAngularSign sine*(n : ℝ))*modeRightPoissonCorrection (n : ℝ) S p.1.val * realAngularMode (2 * Real.pi) (!sine) (n : ℤ) p.2 ∧
    values U.2.2.2.1 p = modeRightPoissonCorrectionSecond (n : ℝ) S p.1.val * realAngularMode (2 * Real.pi) sine (n : ℤ) p.2 ∧
    values U.2.2.2.2.1 p = (correctionAngularSign sine*(n : ℝ))*modeRightPoissonCorrectionFirst (n : ℝ) S p.1.val * realAngularMode (2 * Real.pi) (!sine) (n : ℤ) p.2 ∧
    values U.2.2.2.2.2 p = -(n : ℝ)^2*modeRightPoissonCorrection (n : ℝ) S p.1.val * realAngularMode (2 * Real.pi) sine (n : ℤ) p.2 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (1/(n : ℝ)^2)*(((n : ℝ)^2*modeRightPoissonCorrection (n : ℝ) S p.1.val)*
      realAngularMode (2 * Real.pi) sine (n : ℤ) p.2) = _
    field_simp
  · change (1/(n : ℝ))*(((n : ℝ)*modeRightPoissonCorrectionFirst (n : ℝ) S p.1.val)*
      realAngularMode (2 * Real.pi) sine (n : ℤ) p.2) = _
    field_simp
  · change (correctionAngularSign sine/(n : ℝ))*(((n : ℝ)^2*modeRightPoissonCorrection (n : ℝ) S p.1.val)*
      realAngularMode (2 * Real.pi) (!sine) (n : ℤ) p.2) = _
    field_simp
  · rfl
  · change correctionAngularSign sine*(((n : ℝ)*modeRightPoissonCorrectionFirst (n : ℝ) S p.1.val)*
      realAngularMode (2 * Real.pi) (!sine) (n : ℤ) p.2) = _
    ring
  · change (-1 : ℝ)*(((n : ℝ)^2*modeRightPoissonCorrection (n : ℝ) S p.1.val)*
      realAngularMode (2 * Real.pi) sine (n : ℤ) p.2) = _
    ring

end Steklov.Realization.Analytic.Neck
