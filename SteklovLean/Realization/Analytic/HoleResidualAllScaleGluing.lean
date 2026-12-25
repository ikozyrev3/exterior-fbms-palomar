module

public import SteklovLean.Realization.Analytic.AnnularSourceFamilyGluing
public import SteklovLean.Realization.Analytic.FilledDoublingPhysicalEndConvex
public import SteklovLean.Realization.Analytic.Holder.ScaledSourceNormComparison
public import SteklovLean.Realization.Analytic.HoleGlobalResidualAnnularCompatibility
public import SteklovLean.Realization.Analytic.HoleResidualEndPairGluing

@[expose] public section

/-! Assembly of the actual compatible residuals over every admissible
scale, including their closed inner cut, on the true end. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_d4d2487c_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem holeGlobalUnnormalizedResidualSource_uniform_norm_le {d R s : ℝ}
    (hd0 : FilledRange d) (hd : d≤1/2) (t : Ici (filledDoublingA d))
    (hR : 0<R) (hs : R≤s) (hs1 : s≤1)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0) :
    ‖holeGlobalUnnormalizedResidualSource hd0 hd t hR hs hs1 hα hα1 f hf‖≤
      (holeGlobalMetricResidualConstant α*R/R^2*‖f‖)/R^(α : ℝ) := by
  apply norm_source_le_of_scaled_bound hR hs hs1
  apply (holeGlobalUnnormalizedResidualSource_scaled_norm_le hd0 hd t hR hs hs1 hα hα1 f hf).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg f)
  apply div_le_div_of_nonneg_left
  · exact mul_nonneg (holeGlobalMetricResidualConstant_nonneg hα) hR.le
  · positivity
  · have hs0 := hR.trans_le hs
    nlinarith

theorem exists_holeResidualAllScaleGluing {d R : ℝ}
    (hd0 : FilledRange d) (hd : d≤1/2) (t : Ici (filledDoublingA d)) (θ0 : ℝ)
    (hR : 0<R) (hR1 : R≤1) {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0) :
    let S := filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val,θ0)
    let M := (holeGlobalMetricResidualConstant α*R/R^2*‖f‖)/R^(α : ℝ)
    ∃ q : Source {z : ℂ // z∈S ∧ R≤‖z‖ ∧ ‖z‖≤2*(1:ℝ)} α,
      (∀ s : Icc R 1, ∀ x : {z : ℂ // z∈S ∧ s.val≤‖z‖ ∧ ‖z‖≤2*s.val},
        values q ⟨x.val,x.property.1,s.property.1.trans x.property.2.1,
          by nlinarith [x.property.2.2,s.property.2]⟩=
          values (holeGlobalUnnormalizedResidualSource hd0 hd t hR s.property.1 s.property.2 hα hα1 f hf)
            (holeAnnularEndInclusion S (hR.trans_le s.property.1) x)) ∧
      ‖q‖≤max M (max M (2*M/R^(α : ℝ))) := by
  let S := filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val,θ0)
  let M := (holeGlobalMetricResidualConstant α*R/R^2*‖f‖)/R^(α : ℝ)
  have hM : 0≤M := div_nonneg
    (mul_nonneg (div_nonneg (mul_nonneg (holeGlobalMetricResidualConstant_nonneg hα) hR.le)
      (sq_nonneg R)) (norm_nonneg f)) (Real.rpow_nonneg hR.le _)
  let u := fun s : Icc R 1 => holeAnnularEndSource S (hR.trans_le s.property.1)
    (holeGlobalUnnormalizedResidualSource hd0 hd t hR s.property.1 s.property.2 hα hα1 f hf)
  have hn : ∀ s, ‖u s‖≤M := by
    intro s
    exact (norm_holeAnnularEndSource_le S _ _).trans
      (holeGlobalUnnormalizedResidualSource_uniform_norm_le hd0 hd t hR s.property.1 s.property.2 hα hα1 f hf)
  obtain ⟨q,hq,hqn⟩ := exists_annular_source_family_gluing hR hR1 hM hα u hn (by
    intro s s' x y hxy
    apply holeGlobalUnnormalizedResidualSource_compatible hd0 hd t θ0 hR s.property.1 s'.property.1
      s.property.2 s'.property.2 hα hα1 f hf
    · exact hxy
    · exact x.property.1)
  exact ⟨q,hq,hqn⟩

end Steklov.Realization.Analytic
