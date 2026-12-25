module

public import SteklovLean.Realization.Analytic.BrokenNeckOperator
public import SteklovLean.Realization.Analytic.BrokenNeckProfiles
public import SteklovLean.Realization.Analytic.NeckInhomogeneous
public import SteklovLean.Realization.Analytic.NeckPoissonRadialDefectFar

@[expose] public section

/-! The equation and the gauges of one neck as a continuous linear map of the height and the source coefficients. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set Interface MeasureTheory
local instance localInstance_753917a7_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

section one
variable {S : ℝ} (hS : 0 < S) {α : ℝ≥0}

theorem values_sub_apply {X : Type*} [MetricSpace X] (q q' : Source X α) (p : X) : values (q - q') p = values q p - values q' p := rfl

include hS in
/-- A source on a neck is determined by its values for `|t| < S`. -/
theorem source_ext_interior {X : Type*} [MetricSpace X] {q q' : Source (Icc (-S) S × X) α}
    (h : ∀ t : Icc (-S) S, t.val ∈ Ioo (-S) S → ∀ x, values q (t, x) = values q' (t, x)) : q = q' := by
  refine source_ext fun p => ?_
  obtain ⟨t, x⟩ := p
  have hd : Dense {t : Icc (-S) S | t.val ∈ Ioo (-S) S} := by
    intro t
    rw [closure_subtype]
    have e : ((↑) : Icc (-S) S → ℝ) '' {t : Icc (-S) S | t.val ∈ Ioo (-S) S} = Ioo (-S) S := by
      ext s
      exact ⟨fun ⟨t, h, e⟩ => e ▸ h, fun h => ⟨⟨s, Ioo_subset_Icc_self h⟩, h, rfl⟩⟩
    rw [e, closure_Ioo (by linarith)]
    exact t.2
  have hc (q : Source (Icc (-S) S × X) α) : Continuous fun t => values q (t, x) := (values q).continuous.comp (by fun_prop)
  exact congrFun ((hc q).ext_on hd (hc q') fun t ht => h t ht x) t

/-- The gauges of a full neck. -/
def fullGaugeCLM : NeckC2HolderJet hS.le α →L[ℝ] ℝ × ℝ :=
  let m (sine : Bool) : NeckC2HolderJet hS.le α →L[ℝ] ℝ := (2 : ℝ) • ((continuousAngularMomentCLM sine 1).comp
    ((neckSourceAngularSliceCLM α ⟨0, by linarith, hS.le⟩).comp ((ContinuousLinearMap.fst ℝ _ _).comp (Submodule.subtypeL _))))
  (m false).prod (m true)

theorem fullGaugeCLM_apply (U : NeckC2HolderJet hS.le α) : fullGaugeCLM hS U = (fullNeckGauge hS U false, fullNeckGauge hS U true) := rfl

theorem norm_fullGaugeCLM_le (U : NeckC2HolderJet hS.le α) : ‖fullGaugeCLM hS U‖ ≤ 2 * ‖U‖ := by
  have h (sine : Bool) : ‖fullNeckGauge hS U sine‖ ≤ 2 * ‖U‖ := by
    unfold fullNeckGauge
    rw [norm_mul, Real.norm_ofNat]
    refine mul_le_mul_of_nonneg_left (((continuousAngularMomentCLM sine 1).le_opNorm _).trans ?_) zero_le_two
    refine (mul_le_mul (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_neckSourceAngularSlice_le _ _) (norm_nonneg _) zero_le_one).trans ?_
    rw [one_mul]
    exact norm_fst_le U.val
  exact max_le (h false) (h true)

theorem abs_halfNeckGauge_le (U : NeckC2HolderJet hS.le α) : |halfNeckGauge hS U| ≤ 2 * ‖U‖ := by
  have hpi := Real.pi_pos
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -(Real.pi / 2)) (b := Real.pi / 2) (C := ‖U‖)
    (f := fun θ => Real.sin θ * values U.val.1 (⟨0, by linarith, hS.le⟩, (θ : AddCircle (2 * Real.pi)))) fun θ _ => by
      rw [norm_mul]
      calc _ ≤ 1 * ‖U‖ := mul_le_mul (Real.abs_sin_le_one θ) ((abs_values_le_norm U.val.1 _).trans (norm_fst_le U.val)) (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
  rw [show Real.pi / 2 - -(Real.pi / 2) = Real.pi by ring, abs_of_pos hpi, Real.norm_eq_abs] at h
  unfold halfNeckGauge
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.pi)]
  have key (x : ℝ) : 2 / Real.pi * (x * Real.pi) = 2 * x := by field_simp
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (key ‖U‖)

/-- The gauge of a half neck. -/
def halfGaugeCLM : neckAngularInvariantJetSubmodule hS.le α →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun U => halfNeckGauge hS U.val
      map_add' := halfNeckGauge_add
      map_smul' := fun c U => by
        change (2 / Real.pi) * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.sin θ * (c * values U.val.val.1 _) = c * ((2 / Real.pi) * _)
        simp only [mul_left_comm _ c, intervalIntegral.integral_const_mul] }
    2 fun U => abs_halfNeckGauge_le hS U.val

variable (χ : ForceProfileCutoff) (hα1 : (α : ℝ) ≤ 1)

theorem isFullNeckSolution_iff {q : AngularSource S α} {g : ℝ × ℝ} {U : NeckC2HolderJet hS.le α} {z : ℝ × ℝ} :
    IsFullNeckSolution χ hS q g U z ↔ neckClosedC2JacobiCLM hS.le hα1 U - articleBrokenFullCoreProfileCLM χ α hα1 z = q ∧ fullGaugeCLM hS U = g := by
  have e (t : Icc (-S) S) (θ) : values (neckClosedC2JacobiCLM hS.le hα1 U - articleBrokenFullCoreProfileCLM χ α hα1 z) (t, θ) =
      neckCompatibleJacobiSlice U t θ -
        fullCoreSource χ t.val * (z.1 * circleCosine (2 * Real.pi) 1 θ + z.2 * circleSine (2 * Real.pi) 1 θ) := by
    rw [values_sub_apply, articleBrokenFullCoreProfileCLM_values]
    simp only [realCirclePair, Nat.cast_one]
    rfl
  constructor
  · intro h
    refine ⟨source_ext_interior hS fun t ht θ => ?_, Prod.ext (h.gauge false) (h.gauge true)⟩
    rw [e, h.equation t ht]
    ring
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun t _ θ => ?_, fun sine => by cases sine <;> rfl⟩
    rw [e]
    ring

theorem isHalfNeckSolution_iff {q : HalfAngularSource S α} {g : ℝ} {U : neckAngularInvariantJetSubmodule hS.le α} {z : ℝ} :
    IsHalfNeckSolution χ hS q g U z ↔
      articleBrokenHalfNeckJacobiCLM S hS α hα1 U - articleBrokenHalfCoreProfileCLM χ α hα1 z = q ∧ halfGaugeCLM hS U = g := by
  have e (t : Icc (-S) S) (x : NeckHalfAngle) : values (articleBrokenHalfNeckJacobiCLM S hS α hα1 U - articleBrokenHalfCoreProfileCLM χ α hα1 z) (t, x) =
      neckCompatibleJacobiSlice U.val t (x.val : AddCircle (2 * Real.pi)) - halfCoreSource χ t.val * (z * Real.sin x.val) := by
    have e1 : values (articleBrokenHalfNeckJacobiCLM S hS α hα1 U) (t, x) = neckCompatibleJacobiSlice U.val t (x.val : AddCircle (2 * Real.pi)) :=
      (halfNeckSourceRestrictionCLM_values S α (neckClosedC2JacobiCLM hS.le hα1 U.val) (t, x)).trans
        (neckClosedC2JacobiCLM_values hS.le hα1 U.val (t, (x.val : AddCircle (2 * Real.pi))))
    have e2 : values (articleBrokenHalfCoreProfileCLM (S := S) χ α hα1 z) (t, x) = halfCoreSource χ t.val * (z * Real.sin x.val) :=
      (articleBrokenHalfCoreProfileCLM_values (S := S) χ α hα1 z (t, x)).trans
        ((congrArg (halfCoreSource χ t.val * z * ·) (circleFirstSine_real x.val)).trans (mul_assoc _ _ _))
    exact congrArg₂ (· - ·) e1 e2
  constructor
  · intro h
    refine ⟨source_ext_interior hS fun t ht x => ?_, h.gauge⟩
    rw [e, h.equation t ht]
    ring
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun t _ x => ?_, rfl⟩
    rw [e]
    ring
end one


end Steklov.Realization.Analytic
