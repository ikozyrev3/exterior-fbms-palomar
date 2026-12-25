module

public import SteklovLean.Realization.Analytic.FilledHomogeneousQuotient
public import SteklovLean.Realization.Analytic.FilledPhysicalEndCylinderMap

@[expose] public section

/-! Exact original cut values survive the true angular periodization. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

theorem holeCartesianFixedCutoffComplexValue_zero_closed {R : ℝ} {α : ℝ≥0}
    (f : CircleC2Jet α) (z : ℂ) (hz : 2≤‖z‖) :
    holeCartesianFixedCutoffComplexValue R f z=0 := by
  have he : realPolarPoint ‖z‖ z.arg=Complex.equivRealProdCLM z := by
    apply Prod.ext
    · exact Complex.norm_mul_cos_arg z
    · exact Complex.norm_mul_sin_arg z
  unfold holeCartesianFixedCutoffComplexValue
  rw [← he,holeCartesianFixedCutoffValue_polar R f.val.1 (by linarith)]
  have hc : filledRadialCutoffDerivative 0 ‖z‖=0 := by
    change filledRadialCutoffProfile ‖z‖=0
    apply filledRadialCutoffProfile.zero_of_le_dist
    simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg z),filledRadialCutoffProfile] using hz
  rw [holeFixedCutoffValue,hc,zero_mul]

theorem filledPhysicalQuotientSeed_pullback_inner {d R : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (t0 : Ici (filledDoublingA d)) (θ0 : ℝ)
    (f : CircleC2Jet α)
    (z : filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val,θ0))
    (hz : ‖z.val‖≤1) :
    filledPhysicalQuotientSeed t0 θ0 R f
      (filledDoublingPhysicalEndCylinderMap d (filledDoublingScale d t0.val) (t0.val,θ0) z)=
      holeCartesianFixedCutoffComplexValue R f z.val := by
  rw [filledPhysicalQuotientSeed,physicalCentreQuotientPeriodization_cover
    (filledDoublingScale_pos hd0 hd t0.property)]
  exact verticalPeriodization_eq_on_inner_domain
    (filledDoubling_physical_angular_period_ge_three hd0 hd t0) _
    (S := Set.univ) (by intros; trivial)
    (fun w _ hw ↦ holeCartesianFixedCutoffComplexValue_zero_closed f w hw) (Set.mem_univ _) hz

theorem holeCartesianFixedCutoffComplexValue_cut {R : ℝ} (hR : 0<R) (hR1 : R≤1)
    {α : ℝ≥0} (f : CircleC2Jet α) (θ : AddCircle (2*Real.pi)) :
    holeCartesianFixedCutoffComplexValue R f (holePolarPoint R 1 θ)=f.val.1 θ := by
  obtain ⟨θ,rfl⟩ := QuotientAddGroup.mk_surjective θ
  have he : Complex.equivRealProdCLM (holePolarPoint R 1 (θ : AddCircle (2*Real.pi)))=realPolarPoint R θ := by
    change (R*1*circleCosine (2*Real.pi) 1 (θ : AddCircle (2*Real.pi)),
      R*1*circleSine (2*Real.pi) 1 (θ : AddCircle (2*Real.pi)))=realPolarPoint R θ
    rw [circleFirstCosine_real,circleFirstSine_real]
    simp only [mul_one,realPolarPoint]
  unfold holeCartesianFixedCutoffComplexValue
  rw [he,holeCartesianFixedCutoffValue_polar R f.val.1 hR,
    holeFixedCutoffValue_boundary hR hR1]

theorem filledPhysicalQuotientSeed_cut_values {d R : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (t0 : Ici (filledDoublingA d)) (θ0 : ℝ)
    (hR : 0<R) (hR1 : R≤1) (f : CircleC2Jet α) (θ : AddCircle (2*Real.pi))
    (hend : holePolarPoint R 1 θ∈filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val,θ0)) :
    filledPhysicalQuotientSeed t0 θ0 R f
      (filledDoublingPhysicalEndCylinderMap d (filledDoublingScale d t0.val) (t0.val,θ0)
        ⟨holePolarPoint R 1 θ,hend⟩)=f.val.1 θ := by
  rw [filledPhysicalQuotientSeed_pullback_inner hd0 hd t0 θ0 f _ (by
    rw [holePolarPoint_norm hR.le (by norm_num : (0:ℝ)≤1),mul_one]; exact hR1)]
  exact holeCartesianFixedCutoffComplexValue_cut hR hR1 f θ

theorem filledHomogeneousQuotient_cut_values {d δ R : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hα1 : (α : ℝ)≤1) (hδ : 0≤δ) (hδ1 : δ≤1)
    (t0 : Ici (filledDoublingA d)) (θ0 : ℝ) (hR : 0<R) (hR1 : R≤1)
    (f : CircleC2Jet α) (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α)
    (θ : AddCircle (2*Real.pi))
    (hend : holePolarPoint R 1 θ∈filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val,θ0)) :
    let p := filledDoublingPhysicalEndCylinderMap d (filledDoublingScale d t0.val) (t0.val,θ0)
      ⟨holePolarPoint R 1 θ,hend⟩
    filledHomogeneousQuotient hd hα1 hδ hδ1 t0 θ0 R f C U p=
      f.val.1 θ-filledNativeQuotientCorrection hd hα1 hδ hδ1 C U p := by
  dsimp only
  unfold filledHomogeneousQuotient
  rw [filledPhysicalQuotientSeed_cut_values hd0 hd t0 θ0 hR hR1 f θ hend]


end Steklov.Realization.Analytic
