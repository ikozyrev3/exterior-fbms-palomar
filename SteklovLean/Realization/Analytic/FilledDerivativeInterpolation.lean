module

public import SteklovLean.Realization.Analytic.FilledLowerHolderFromBounds
public import SteklovLean.Realization.Analytic.FilledUnitSourceNormRecovery
public import SteklovLean.Realization.Analytic.Holder.OneSidedDerivativeInterpolation
public import SteklovLean.Realization.Analytic.Holder.ScaleInterpolation

@[expose] public section

/-! Actual first derivatives of compatible closed-cylinder jets admit
interpolation using forward segments, uniformly in the radial endpoint. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set

theorem abs_filledC2_coordinate_le_norm {a : ℝ} {α : ℝ≥0}
    (U : FilledC2HolderJet a α) (i : Fin 6) (p : FilledCylinder a) :
    |values (U.val i) p| ≤ ‖U‖ :=
  (abs_values_le_norm _ _).trans (norm_filledC2HolderJet_coordinate_le U i)

theorem filledC2_radial_derivative_interpolation {a A h : ℝ} {α : ℝ≥0}
    (U : FilledC2HolderJet a α) (hh : 0 < h)
    (hvalue : ∀ p, |values (U.val 0) p| ≤ A) (p : FilledCylinder a) :
    |values (U.val 1) p| ≤ 2*A/h+‖U‖*h := by
  have hret (x : ℝ) (hx : a ≤ x) : halfLineRetraction a x = ⟨x,hx⟩ :=
    Subtype.ext (halfLineRetraction_eq hx)
  have hf (x : ℝ) (hx : a ≤ x) :
      HasDerivWithinAt (fun y => values (U.val 0) (halfLineRetraction a y,p.2))
        (values (U.val 1) (halfLineRetraction a x,p.2)) (Ici a) x := by
    simpa only [filledC2EdgeIndices, hret x hx] using!
      filledC2HolderJet_radial_derivative U 0 ⟨x,hx⟩ p.2
  have hg (x : ℝ) (hx : a ≤ x) :
      HasDerivWithinAt (fun y => values (U.val 1) (halfLineRetraction a y,p.2))
        (values (U.val 3) (halfLineRetraction a x,p.2)) (Ici a) x := by
    simpa only [filledC2EdgeIndices, hret x hx] using!
      filledC2HolderJet_radial_derivative U 1 ⟨x,hx⟩ p.2
  have he := abs_derivative_le_of_halfLine_bounds p.1.property hh (norm_nonneg U)
    hf hg (fun x _ => hvalue (halfLineRetraction a x,p.2))
    (fun x _ => abs_filledC2_coordinate_le_norm U 3 (halfLineRetraction a x,p.2))
  have hp : halfLineRetraction a p.1.val = p.1 := Subtype.ext (halfLineRetraction_eq p.1.property)
  simpa only [hp, Prod.mk.eta] using he

theorem filledC2_angular_derivative_interpolation {a A h : ℝ} {α : ℝ≥0}
    (U : FilledC2HolderJet a α) (hh : 0 < h)
    (hvalue : ∀ p, |values (U.val 0) p| ≤ A) (p : FilledCylinder a) :
    |values (U.val 2) p| ≤ 2*A/h+‖U‖*h := by
  obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective p.2
  have hf (y : ℝ) (_ : x ≤ y) :
      HasDerivWithinAt (fun z : ℝ => values (U.val 0) (p.1,(z : AddCircle (2*Real.pi))))
        (values (U.val 2) (p.1,(y : AddCircle (2*Real.pi)))) (Ici x) y := by
    simpa only [filledC2EdgeIndices] using!
      (filledC2HolderJet_angular_derivative U 0 p.1 y).hasDerivWithinAt (s := Ici x)
  have hg (y : ℝ) (_ : x ≤ y) :
      HasDerivWithinAt (fun z : ℝ => values (U.val 2) (p.1,(z : AddCircle (2*Real.pi))))
        (values (U.val 5) (p.1,(y : AddCircle (2*Real.pi)))) (Ici x) y := by
    simpa only [filledC2EdgeIndices] using!
      (filledC2HolderJet_angular_derivative U 2 p.1 y).hasDerivWithinAt (s := Ici x)
  have he := abs_derivative_le_of_halfLine_bounds (le_refl x) hh (norm_nonneg U)
    hf hg (fun y _ => hvalue (p.1,(y : AddCircle (2*Real.pi))))
    (fun y _ => abs_filledC2_coordinate_le_norm U 5 (p.1,(y : AddCircle (2*Real.pi))))
  simpa only [hx] using he

theorem filledC2_first_derivative_interpolation {a A h : ℝ} {α : ℝ≥0}
    (U : FilledC2HolderJet a α) (hh : 0 < h)
    (hvalue : ∀ p, |values (U.val 0) p| ≤ A) (i : Fin 2) (p : FilledCylinder a) :
    |values (U.val (⟨i.val+1, by omega⟩ : Fin 6)) p| ≤ 2*A/h+‖U‖*h := by
  fin_cases i
  · exact filledC2_radial_derivative_interpolation U hh hvalue p
  · exact filledC2_angular_derivative_interpolation U hh hvalue p

theorem norm_filledC2_lower_coordinate_scale_le {a M r : ℝ} {α : ℝ≥0}
    (U : FilledC2HolderJet a α) (hα1 : (α : ℝ) ≤ 1) (hM : 0 ≤ M) (hr : 0 < r)
    (i : Fin 3) (hv : ∀ p, |values (U.val i.castSucc.castSucc.castSucc) p| ≤ M) :
    ‖U.val i.castSucc.castSucc.castSucc‖ ≤
      2*max M (2*M/r^(α : ℝ)+(2*‖U‖)*r^(1-(α : ℝ))) := by
  apply filledUnit_source_norm_le_of_patch_bound _ (by positivity)
  intro t θ
  exact norm_source_le_of_lipschitz_scale_bounds hα1 _ hM (by positivity) hr
    (fun x => hv (filledUnitPatchMap t θ x))
    (filledC2_lower_coordinate_unit_lipschitz U (norm_nonneg U) i
      (abs_filledC2_coordinate_le_norm U) t θ)

theorem norm_filledC2_first_coordinate_scale_le {a A h r : ℝ} {α : ℝ≥0}
    (U : FilledC2HolderJet a α) (hα1 : (α : ℝ) ≤ 1) (hA : 0 ≤ A)
    (hh : 0 < h) (hr : 0 < r) (hv : ∀ p, |values (U.val 0) p| ≤ A) (i : Fin 2) :
    ‖U.val (⟨i.val+1, by omega⟩ : Fin 6)‖ ≤
      (2+4/r^(α : ℝ))*(2*A/h+‖U‖*h)+4*‖U‖*r^(1-(α : ℝ)) := by
  have hM : 0 ≤ 2*A/h+‖U‖*h := by positivity
  have he := norm_filledC2_lower_coordinate_scale_le U hα1 hM hr
    (⟨i.val+1, by omega⟩ : Fin 3) (filledC2_first_derivative_interpolation U hh hv i)
  have he' : ‖U.val (⟨i.val+1, by omega⟩ : Fin 6)‖ ≤
      2*max (2*A/h+‖U‖*h)
        (2*(2*A/h+‖U‖*h)/r^(α : ℝ)+(2*‖U‖)*r^(1-(α : ℝ))) := he
  apply he'.trans
  have hc : 0 ≤ 2*(2*A/h+‖U‖*h)/r^(α : ℝ)+(2*‖U‖)*r^(1-(α : ℝ)) := by positivity
  calc
    2*max (2*A/h+‖U‖*h) _ ≤
        2*((2*A/h+‖U‖*h)+(2*(2*A/h+‖U‖*h)/r^(α : ℝ)+(2*‖U‖)*r^(1-(α : ℝ)))) :=
      mul_le_mul_of_nonneg_left (max_le_add_of_nonneg hM hc) (by norm_num)
    _ = _ := by ring

theorem filledC2_first_coordinate_absorption {α : ℝ≥0}
    (hα : (α : ℝ) < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a A : ℝ} (U : FilledC2HolderJet a α),
      0 ≤ A → (∀ p, |values (U.val 0) p| ≤ A) → ∀ i : Fin 2,
      ‖U.val (⟨i.val+1, by omega⟩ : Fin 6)‖ ≤ ε*‖U‖+C*A := by
  obtain ⟨r,hr,hrp⟩ := exists_pos_scale_rpow_lt (sub_pos.mpr hα)
    (show 0 < ε/16 by positivity)
  let D : ℝ := 2+4/r^(α : ℝ)
  have hD : 0 < D := by dsimp [D]; positivity
  let h : ℝ := ε/(4*D)
  have hh : 0 < h := by dsimp [h]; positivity
  have heq : D*h = ε/4 := by dsimp [h]; field_simp
  refine ⟨2*D/h, by positivity, ?_⟩
  intro a A U hA hv i
  have he := norm_filledC2_first_coordinate_scale_le U hα.le hA hh hr hv i
  change ‖U.val (⟨i.val+1, by omega⟩ : Fin 6)‖ ≤ D*(2*A/h+‖U‖*h)+4*‖U‖*r^(1-(α : ℝ)) at he
  have hc : D*h+4*r^(1-(α : ℝ)) ≤ ε := by linarith
  calc
    ‖U.val (⟨i.val+1, by omega⟩ : Fin 6)‖ ≤ D*(2*A/h+‖U‖*h)+4*‖U‖*r^(1-(α : ℝ)) := he
    _ = (D*h+4*r^(1-(α : ℝ)))*‖U‖+(2*D/h)*A := by ring
    _ ≤ ε*‖U‖+(2*D/h)*A := add_le_add (mul_le_mul_of_nonneg_right hc (norm_nonneg U)) le_rfl

theorem filledC2_value_coordinate_absorption {α : ℝ≥0}
    (hα : (α : ℝ) < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a A : ℝ} (U : FilledC2HolderJet a α),
      0 ≤ A → (∀ p, |values (U.val 0) p| ≤ A) →
      ‖U.val 0‖ ≤ ε*‖U‖+C*A := by
  obtain ⟨r,hr,hrp⟩ := exists_pos_scale_rpow_lt (sub_pos.mpr hα)
    (show 0 < ε/4 by positivity)
  refine ⟨2+4/r^(α : ℝ), by positivity, ?_⟩
  intro a A U hA hv
  have he := norm_filledC2_lower_coordinate_scale_le U hα.le hA hr 0 hv
  have he' : ‖U.val 0‖ ≤ 2*max A (2*A/r^(α : ℝ)+(2*‖U‖)*r^(1-(α : ℝ))) := he
  calc
    ‖U.val 0‖ ≤ 2*max A (2*A/r^(α : ℝ)+(2*‖U‖)*r^(1-(α : ℝ))) := he'
    _ ≤ 2*(A+(2*A/r^(α : ℝ)+(2*‖U‖)*r^(1-(α : ℝ)))) :=
      mul_le_mul_of_nonneg_left (max_le_add_of_nonneg hA (by positivity)) (by norm_num)
    _ = (4*r^(1-(α : ℝ)))*‖U‖+(2+4/r^(α : ℝ))*A := by ring
    _ ≤ ε*‖U‖+(2+4/r^(α : ℝ))*A :=
      add_le_add (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg U)) le_rfl

theorem filledC2_lower_coordinates_absorption {α : ℝ≥0}
    (hα : (α : ℝ) < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a A : ℝ} (U : FilledC2HolderJet a α),
      0 ≤ A → (∀ p, |values (U.val 0) p| ≤ A) →
      ‖U.val 0‖+‖U.val 1‖+‖U.val 2‖ ≤ ε*‖U‖+C*A := by
  obtain ⟨C₀,hC₀,h₀⟩ := filledC2_value_coordinate_absorption hα (show 0 < ε/3 by positivity)
  obtain ⟨C₁,hC₁,h₁⟩ := filledC2_first_coordinate_absorption hα (show 0 < ε/3 by positivity)
  refine ⟨C₀+2*C₁, by positivity, ?_⟩
  intro a A U hA hv
  have hv0 := h₀ U hA hv
  have hv1 := h₁ U hA hv 0
  have hv2 := h₁ U hA hv 1
  change ‖U.val 1‖ ≤ (ε/3)*‖U‖+C₁*A at hv1
  change ‖U.val 2‖ ≤ (ε/3)*‖U‖+C₁*A at hv2
  linarith

end Steklov.Realization.Analytic
