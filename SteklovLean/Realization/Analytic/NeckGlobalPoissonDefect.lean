module

public import SteklovLean.Realization.Analytic.Holder.CirclePoissonRadialFarBound
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonRadialNormBound
public import SteklovLean.Realization.Analytic.NeckGlobalSourceExtension

@[expose] public section

/-! Actual source slices and radial defect on the entire cylinder. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set MeasureTheory
local instance localInstance_c8ea0a48_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def globalSourceAngularSlice {α : ℝ≥0} (q : Source GlobalAngularCylinder α) (s : ℝ) : C(AddCircle (2 * Real.pi),ℝ) :=
  ⟨fun θ => values q (s,θ),(values q).continuous.comp (continuous_const.prodMk continuous_id)⟩

theorem norm_globalSourceAngularSlice_le {α : ℝ≥0} (q : Source GlobalAngularCylinder α) (s : ℝ) :
    ‖globalSourceAngularSlice q s‖ ≤ ‖q‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg q)).mpr
  intro θ
  exact abs_values_le_norm q (s,θ)

theorem norm_globalSourceAngularSlice_sub_le {α : ℝ≥0} (q : Source GlobalAngularCylinder α) (s t : ℝ) :
    ‖globalSourceAngularSlice q s - globalSourceAngularSlice q t‖ ≤ ‖q‖ * |s-t|^(α : ℝ) := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro θ
  have h := values_holder_bound q (s,θ) (t,θ)
  simpa only [globalSourceAngularSlice,ContinuousMap.sub_apply,ContinuousMap.coe_mk,
    Real.norm_eq_abs,Prod.dist_eq,dist_self,max_eq_left dist_nonneg,Real.dist_eq,max_eq_left (abs_nonneg (s-t))] using! h

def globalPoissonRadialDefect {α : ℝ≥0} (q : Source GlobalAngularCylinder α) (s d : ℝ)
    (θ : AddCircle (2 * Real.pi)) : ℝ :=
  Real.exp (-d) * circlePoissonRadialValue (Real.exp (-d))
    (globalSourceAngularSlice q s - globalSourceAngularSlice q (s+d)) θ

theorem abs_globalPoissonRadialDefect_near_le {α : ℝ≥0} (q : Source GlobalAngularCylinder α)
    (s : ℝ) {d : ℝ} (hd : 0 < d) (hr : (1 : ℝ)/2 ≤ Real.exp (-d))
    (θ : AddCircle (2 * Real.pi)) :
    |globalPoissonRadialDefect q s d θ| ≤ 4 * ‖q‖ * d^((α : ℝ)-1) := by
  have hr1 : Real.exp (-d) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h0 := abs_circlePoissonRadialValue_le_norm hr hr1
    (globalSourceAngularSlice q s - globalSourceAngularSlice q (s+d)) θ
  have h1 : ‖globalSourceAngularSlice q s - globalSourceAngularSlice q (s+d)‖ ≤ ‖q‖ * d^(α : ℝ) := by
    have h := norm_globalSourceAngularSlice_sub_le q s (s+d)
    simpa only [show s-(s+d) = -d by ring,abs_neg,abs_of_pos hd] using h
  unfold globalPoissonRadialDefect
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-d) * ((4/(1-Real.exp (-d))) * ‖globalSourceAngularSlice q s - globalSourceAngularSlice q (s+d)‖) :=
      mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le
    _ ≤ Real.exp (-d) * ((4/(1-Real.exp (-d))) * (‖q‖ * d^(α : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (Real.exp_pos _).le
    _ = (Real.exp (-d)/(1-Real.exp (-d))) * (4 * ‖q‖ * d^(α : ℝ)) := by ring
    _ ≤ (1/d) * (4 * ‖q‖ * d^(α : ℝ)) :=
      mul_le_mul_of_nonneg_right (exp_neg_div_one_sub_exp_neg_le_inv hd) (by positivity)
    _ = _ := by rw [Real.rpow_sub hd,Real.rpow_one]; ring

theorem abs_globalPoissonRadialDefect_far_le {α : ℝ≥0} (q : Source GlobalAngularCylinder α)
    (s : ℝ) {d : ℝ} (hr : Real.exp (-d) ≤ (1 : ℝ)/2) (θ : AddCircle (2 * Real.pi)) :
    |globalPoissonRadialDefect q s d θ| ≤ 160 * ‖q‖ * Real.exp (-d) := by
  have h0 := abs_circlePoissonRadialValue_le_small_radius (Real.exp_pos _).le hr
    (globalSourceAngularSlice q s - globalSourceAngularSlice q (s+d)) θ
  have h1 : ‖globalSourceAngularSlice q s - globalSourceAngularSlice q (s+d)‖ ≤ 2 * ‖q‖ :=
    (norm_sub_le _ _).trans ((add_le_add (norm_globalSourceAngularSlice_le q s)
      (norm_globalSourceAngularSlice_le q (s+d))).trans_eq (by ring))
  unfold globalPoissonRadialDefect
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  exact ((mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 80))
      (Real.exp_pos _).le)).trans_eq (by ring)

theorem continuous_globalPoissonRadialDefect {α : ℝ≥0} (q : Source GlobalAngularCylinder α) :
    Continuous (fun p : Ioi (0 : ℝ) × (ℝ × AddCircle (2 * Real.pi)) =>
      globalPoissonRadialDefect q p.2.1 p.1.val p.2.2) := by
  let : LocallyCompactSpace (Ioi (0 : ℝ)) := isOpen_Ioi.isLocallyClosed.locallyCompactSpace
  let X := Ioi (0 : ℝ) × (ℝ × AddCircle (2 * Real.pi))
  have hr : Continuous (fun p : X => Real.exp (-p.1.val)) := by dsimp [X]; fun_prop
  have hk : Continuous (fun p : X × AddCircle (2 * Real.pi) => circlePoissonRadialKernel (Real.exp (-p.1.1.val)) p.2) := by
    have hp : Continuous (fun p : X × AddCircle (2 * Real.pi) => (Real.exp (-p.1.1.val),p.2)) := by dsimp [X]; fun_prop
    have h := continuousOn_circlePoissonRadialKernel_joint.comp_continuous hp (fun p =>
      ⟨⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_neg_of_pos p.1.1.property)⟩,mem_univ _⟩)
    simpa only [Function.comp_def] using! h
  have hq : Continuous (fun p : X × AddCircle (2 * Real.pi) =>
      values q (p.1.2.1,p.1.2.2-p.2) - values q (p.1.2.1+p.1.1.val,p.1.2.2-p.2)) := by
    exact ((values q).continuous.comp (by dsimp [X]; fun_prop)).sub
      ((values q).continuous.comp (by dsimp [X]; fun_prop))
  have hi := continuous_parametric_integral_of_continuous
    (f := fun p : X => fun y : AddCircle (2 * Real.pi) => circlePoissonRadialKernel (Real.exp (-p.1.val)) y *
      (values q (p.2.1,p.2.2-y) - values q (p.2.1+p.1.val,p.2.2-y)))
    (μ := (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi)))) (hk.mul hq) isCompact_univ
  simpa only [globalPoissonRadialDefect,circlePoissonRadialValue,Measure.restrict_univ,globalSourceAngularSlice,
    ContinuousMap.sub_apply,ContinuousMap.coe_mk] using! hr.mul hi

end Steklov.Realization.Analytic.Neck
