module

public import SteklovLean.Realization.Analytic.HoleResidualLogarithmicBandMass
public import SteklovLean.Realization.Analytic.HoleResidualSharpCompactSource

@[expose] public section

/-! Physical L1 mass over the entire actual end, combining the inner hole,
the constructed logarithmic cover and exact exterior vanishing. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_7826fbad_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem physical_source_end_mass_le_inner_add_band {α : ℝ≥0} (q : Source ℂ α)
    {S : Set ℂ} (hS : MeasurableSet S) {R : ℝ} (hR : R≤2)
    (hz : ∀ z∈S, 2≤‖z‖ → values q z=0) :
    (∫ z in S, |values q z| ∂volume)≤
      (∫ z in {z : ℂ | z∈S ∧ ‖z‖≤R}, |values q z| ∂volume)+
      (∫ z in {z : ℂ | z∈S ∧ R≤‖z‖ ∧ ‖z‖≤2}, |values q z| ∂volume) := by
  have heq : (∫ z in S, |values q z| ∂volume)=
      ∫ z in {z : ℂ | z∈S ∧ ‖z‖≤2}, |values q z| ∂volume := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS (fun z hz => hz.1)
    intro z hzs
    have hzn : 2≤‖z‖ := by
      by_contra hn
      exact hzs.2 ⟨hzs.1,le_of_lt (lt_of_not_ge hn)⟩
    rw [hz z hzs.1 hzn,abs_zero]
  have hsets : {z : ℂ | z∈S ∧ ‖z‖≤2}=
      {z : ℂ | z∈S ∧ ‖z‖≤R}∪{z : ℂ | z∈S ∧ R≤‖z‖ ∧ ‖z‖≤2} := by
    ext z
    constructor
    · intro hz
      by_cases hzr : ‖z‖≤R
      · exact Or.inl ⟨hz.1,hzr⟩
      · exact Or.inr ⟨hz.1,le_of_not_ge hzr,hz.2⟩
    · rintro (hz|hz)
      · exact ⟨hz.1,hz.2.trans hR⟩
      · exact ⟨hz.1,hz.2.2⟩
  rw [heq,hsets]
  exact physical_source_union_mass_le q
    (physical_source_abs_integrableOn q (a := R) (by intro z hz; simpa only [Metric.mem_closedBall,dist_zero_right] using hz.2))
    (physical_source_abs_integrableOn q (a := 2) (by intro z hz; simpa only [Metric.mem_closedBall,dist_zero_right] using hz.2.2))

theorem holeResidual_end_mass_le {d R : ℝ}
    (hd0 : FilledRange d) (hd : d≤1/2) (t : Ici (filledDoublingA d)) (θ0 : ℝ)
    (hR : 0<R) (hR1 : R≤1) {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0) (q : Source ℂ α)
    (hq : ∀ s : Icc R 1, ∀ x : {z : ℂ //
        z∈filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val,θ0) ∧
        s.val≤‖z‖ ∧ ‖z‖≤2*s.val}, values q x.val=
      values (holeGlobalUnnormalizedResidualSource hd0 hd t hR s.property.1 s.property.2 hα hα1 f hf)
        (holeAnnularEndInclusion _ (hR.trans_le s.property.1) x))
    (hqabs : ∀ z : ℂ, |values q z|≤(holeResidualSharpCompactConstant α/R)*‖f‖)
    (hz : ∀ z∈filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val,θ0),
      2≤‖z‖ → values q z=0) :
    (∫ z in filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val,θ0), |values q z| ∂volume)≤
      Real.pi*holeResidualSharpCompactConstant α*R*‖f‖+
      (2+|Real.log R|/Real.log 2)*(4*Real.pi*holeGlobalMetricResidualConstant α*R*‖f‖) := by
  let S := filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val,θ0)
  have hS : MeasurableSet S := by
    have he : S={z : ℂ | filledDoublingScale d t.val*(filledDoublingA d-t.val)≤z.re} :=
      Set.ext (fun z => mem_filledDoublingComplexEndDomain_iff (filledDoublingScale_pos hd0 hd t.property) (t.val,θ0) z)
    rw [he]
    exact measurableSet_le measurable_const Complex.continuous_re.measurable
  apply (physical_source_end_mass_le_inner_add_band q hS (by linarith : R≤2) hz).trans
  apply add_le_add
  · apply physical_source_inverse_radius_mass_le q hR (holeResidualSharpCompactConstant_nonneg hα) (norm_nonneg f)
    · intro z hz
      simpa only [Metric.mem_closedBall,dist_zero_right] using hz.2
    · intro z hz
      exact hqabs z
  · exact holeResidual_logarithmic_band_mass_le hd0 hd t θ0 hR hR1 hα hα1 f hf q hq

end Steklov.Realization.Analytic
