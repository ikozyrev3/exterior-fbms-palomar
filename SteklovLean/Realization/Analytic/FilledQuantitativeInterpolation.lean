module

public import SteklovLean.Realization.Analytic.FilledDerivativeInterpolation
public import SteklovLean.Realization.Analytic.FilledJacobiLocalization

@[expose] public section

/-! Quantitative interpolation at one explicit scale. Keeping the scale
visible avoids untracked constants in subsequent nested cutoff iteration. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder

theorem filledInterpolation_scale_coefficients {α : ℝ≥0} (hα1 : (α : ℝ)≤1)
    {r : ℝ} (hr : 0<r) (hr1 : r≤1) :
    (2+4/r^(α : ℝ))*r≤6*r^(1-(α : ℝ)) ∧
    (2+4/r^(α : ℝ))*(2/r)≤12/r^2 ∧ (2+4/r^(α : ℝ))≤6/r^2 := by
  have hp : 0<r^(α : ℝ) := Real.rpow_pos_of_pos hr _
  have hp1 : r^(α : ℝ)≤1 := Real.rpow_le_one hr.le hr1 α.property
  have hrp : r≤r^(α : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr hr1 hα1
  have hb : r/r^(α : ℝ)=r^(1-(α : ℝ)) := by
    rw [Real.rpow_sub hr,Real.rpow_one]
  have hDp : 2+4/r^(α : ℝ)≤6/r^(α : ℝ) := by
    apply (le_div_iff₀ hp).mpr
    have he : (4/r^(α : ℝ))*r^(α : ℝ)=4 := div_mul_cancel₀ _ hp.ne'
    nlinarith only [hp1,he]
  have hDr : 2+4/r^(α : ℝ)≤6/r := hDp.trans
    (div_le_div_of_nonneg_left (by norm_num) hr hrp)
  refine ⟨?_,?_,?_⟩
  · calc
      (2+4/r^(α : ℝ))*r≤(6/r^(α : ℝ))*r := mul_le_mul_of_nonneg_right hDp hr.le
      _ = 6*(r/r^(α : ℝ)) := by ring
      _ = _ := by rw [hb]
  · exact (mul_le_mul_of_nonneg_right hDr (by positivity : 0≤2/r)).trans_eq (by field_simp; ring)
  · exact hDr.trans (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hr) (by nlinarith only [hr,hr1]))

theorem filledC2_first_coordinate_quantitative_interpolation {a A r : ℝ} {α : ℝ≥0}
    (hα1 : (α : ℝ)≤1) (hr : 0<r) (hr1 : r≤1) (U : FilledC2HolderJet a α)
    (hA : 0≤A) (hv : ∀ p, |values (U.val 0) p|≤A) (i : Fin 2) :
    ‖U.val (⟨i.val+1,by omega⟩ : Fin 6)‖≤
      (10*r^(1-(α : ℝ)))*‖U‖+(12/r^2)*A := by
  have he := norm_filledC2_first_coordinate_scale_le U hα1 hA hr hr hv i
  obtain ⟨hN,hC,_⟩ := filledInterpolation_scale_coefficients hα1 hr hr1
  have hN' := mul_le_mul_of_nonneg_right hN (norm_nonneg U)
  have hC' := mul_le_mul_of_nonneg_right hC hA
  apply he.trans
  calc
    (2+4/r^(α : ℝ))*(2*A/r+‖U‖*r)+4*‖U‖*r^(1-(α : ℝ))=
        (2+4/r^(α : ℝ))*r*‖U‖+(2+4/r^(α : ℝ))*(2/r)*A+4*‖U‖*r^(1-(α : ℝ)) := by ring
    _ ≤ (6*r^(1-(α : ℝ)))*‖U‖+(12/r^2)*A+4*‖U‖*r^(1-(α : ℝ)) :=
      add_le_add (add_le_add hN' hC') le_rfl
    _ = _ := by ring

theorem filledC2_value_coordinate_quantitative_interpolation {a A r : ℝ} {α : ℝ≥0}
    (hα1 : (α : ℝ)≤1) (hr : 0<r) (hr1 : r≤1) (U : FilledC2HolderJet a α)
    (hA : 0≤A) (hv : ∀ p, |values (U.val 0) p|≤A) :
    ‖U.val 0‖≤(4*r^(1-(α : ℝ)))*‖U‖+(6/r^2)*A := by
  have he := norm_filledC2_lower_coordinate_scale_le U hα1 hA hr 0 hv
  have hmax : 2*max A (2*A/r^(α : ℝ)+(2*‖U‖)*r^(1-(α : ℝ)))≤
      (4*r^(1-(α : ℝ)))*‖U‖+(2+4/r^(α : ℝ))*A := by
    exact (mul_le_mul_of_nonneg_left (max_le_add_of_nonneg hA (by positivity))
      (by norm_num : (0 : ℝ)≤2)).trans_eq (by ring)
  have hC := (filledInterpolation_scale_coefficients hα1 hr hr1).2.2
  have hCA := mul_le_mul_of_nonneg_right hC hA
  exact he.trans (hmax.trans (by nlinarith only [hCA]))

theorem filledC2_lower_coordinates_quantitative_interpolation {a A r : ℝ} {α : ℝ≥0}
    (hα1 : (α : ℝ)≤1) (hr : 0<r) (hr1 : r≤1) (U : FilledC2HolderJet a α)
    (hA : 0≤A) (hv : ∀ p, |values (U.val 0) p|≤A) :
    ‖U.val 0‖+‖U.val 1‖+‖U.val 2‖≤
      (24*r^(1-(α : ℝ)))*‖U‖+(30/r^2)*A := by
  have h0 := filledC2_value_coordinate_quantitative_interpolation hα1 hr hr1 U hA hv
  have h1 := filledC2_first_coordinate_quantitative_interpolation hα1 hr hr1 U hA hv 0
  have h2 := filledC2_first_coordinate_quantitative_interpolation hα1 hr hr1 U hA hv 1
  change ‖U.val 1‖≤_ at h1
  change ‖U.val 2‖≤_ at h2
  exact (add_le_add (add_le_add h0 h1) h2).trans_eq (by ring)

theorem filledJetJacobiCommutator_quantitative_interpolation {a A r M : ℝ} {α : ℝ≥0}
    (hα1 : (α : ℝ)≤1) (hr : 0<r) (hr1 : r≤1) (hM : 0≤M)
    (χ U : FilledC2HolderJet a α) (hχ : ‖χ‖≤M)
    (hA : 0≤A) (hv : ∀ p, |values (U.val 0) p|≤A) :
    ‖filledJetJacobiCommutator χ U‖≤
      (96*M*r^(1-(α : ℝ)))*‖U‖+(120*M/r^2)*A := by
  have he := filledC2_lower_coordinates_quantitative_interpolation hα1 hr hr1 U hA hv
  calc
    ‖filledJetJacobiCommutator χ U‖≤4*‖χ‖*(‖U.val 0‖+‖U.val 1‖+‖U.val 2‖) :=
      norm_filledJetJacobiCommutator_le_lower χ U
    _ ≤ (4*M)*(‖U.val 0‖+‖U.val 1‖+‖U.val 2‖) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hχ (by norm_num)) (by positivity)
    _ ≤ (4*M)*((24*r^(1-(α : ℝ)))*‖U‖+(30/r^2)*A) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

end Steklov.Realization.Analytic
