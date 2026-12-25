module

public import SteklovLean.Realization.Analytic.HoleNativeResidualClosedSupport
public import SteklovLean.Realization.Analytic.HoleResidualAllScaleGluing
public import SteklovLean.Realization.Analytic.OuterZeroSourceExtension

@[expose] public section

/-! One genuine Source on the complete exterior of the inner hole in the
actual end, equal to the native residual everywhere outside the cut. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_8b7e6a42_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem exists_holeResidualExteriorSource {d R : ℝ}
    (hd0 : FilledRange d) (hd : d≤1/2) (t : Ici (filledDoublingA d)) (θ0 : ℝ)
    (hR : 0<R) (hR1 : R≤1) {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0) :
    let S := filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val,θ0)
    let M := (holeGlobalMetricResidualConstant α*R/R^2*‖f‖)/R^(α : ℝ)
    ∃ q : Source {z : ℂ // z∈S ∧ R≤‖z‖} α,
      (∀ s : Icc R 1, ∀ x : {z : ℂ // z∈S ∧ s.val≤‖z‖ ∧ ‖z‖≤2*s.val},
        values q ⟨x.val,x.property.1,s.property.1.trans x.property.2.1⟩=
          values (holeGlobalUnnormalizedResidualSource hd0 hd t hR s.property.1 s.property.2 hα hα1 f hf)
            (holeAnnularEndInclusion S (hR.trans_le s.property.1) x)) ∧
      (∀ z, R<‖z.val‖ → values q z=holeGlobalResidualPointValue hd0 hd t θ0 R f z.val) ∧
      (∀ z, 2≤‖z.val‖ → values q z=0) ∧
      ‖q‖≤2*(max M (max M (2*M/R^(α : ℝ)))) := by
  let S := filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val,θ0)
  obtain ⟨g,hg,hgn⟩ := exists_holeResidualAllScaleGluing hd0 hd t θ0 hR hR1 hα hα1 f hf
  have hboundary : ∀ z, ‖z.val‖=2*(1:ℝ) → values g z=0 := by
    intro z hz
    let x : {z : ℂ // z∈S ∧ (1:ℝ)≤‖z‖ ∧ ‖z‖≤2*(1:ℝ)} :=
      ⟨z.val,z.property.1,by linarith,by linarith⟩
    exact (hg ⟨1,hR1,le_rfl⟩ x).trans
      (holeGlobalUnnormalizedResidualSource_zero_closed_exterior hd0 hd t hR hR1 le_rfl hα hα1 f hf
        (holeAnnularEndInclusion S (by norm_num : (0:ℝ)<1) x) (by change 2≤‖z.val‖; linarith))
  have hk := filledDoublingScale_pos hd0 hd t.property
  obtain ⟨q,he,hzero,hqn⟩ := exists_outer_zero_source_extension
    (convex_filledDoublingComplexEndDomain hk (t.val,θ0))
    (zero_mem_filledDoublingComplexEndDomain hk (t.val,θ0) t.property)
    (by norm_num : (0:ℝ)<2*(1:ℝ)) (by linarith : R≤2*(1:ℝ)) hα hα1.le g hboundary
  have hvalues : ∀ s : Icc R 1, ∀ x : {z : ℂ // z∈S ∧ s.val≤‖z‖ ∧ ‖z‖≤2*s.val},
      values q ⟨x.val,x.property.1,s.property.1.trans x.property.2.1⟩=
        values (holeGlobalUnnormalizedResidualSource hd0 hd t hR s.property.1 s.property.2 hα hα1 f hf)
          (holeAnnularEndInclusion S (hR.trans_le s.property.1) x) := by
    intro s x
    exact (he ⟨x.val,x.property.1,s.property.1.trans x.property.2.1,
      by nlinarith [x.property.2.2,s.property.2]⟩).trans (hg s x)
  refine ⟨q,hvalues,?_,?_,hqn.trans (mul_le_mul_of_nonneg_left hgn (by norm_num))⟩
  · intro z hzR
    by_cases hz2 : ‖z.val‖≤2
    · let s : Icc R 1 := ⟨max R (‖z.val‖/2),le_max_left _ _,max_le hR1 (by linarith)⟩
      have hslo : s.val≤‖z.val‖ := max_le hzR.le (by linarith [norm_nonneg z.val])
      have hshi : ‖z.val‖≤2*s.val := by
        have h := le_max_right R (‖z.val‖/2)
        change ‖z.val‖≤2*max R (‖z.val‖/2)
        linarith
      have hh := hvalues s ⟨z.val,z.property.1,hslo,hshi⟩
      exact hh.trans (holeGlobalUnnormalizedResidualSource_point hd0 hd t θ0 hR s.property.1 s.property.2
        hα hα1 f hf _ hzR z.property.1)
    · rw [hzero z (by linarith)]
      exact (holeGlobalResidualPointValue_zero_closed_exterior hd0 hd t θ0 hR hR1 hα hα1 f hf
        z.val (le_of_not_ge hz2) z.property.1).symm
  · intro z hz
    exact hzero z (by simpa only [mul_one] using hz)

end Steklov.Realization.Analytic
