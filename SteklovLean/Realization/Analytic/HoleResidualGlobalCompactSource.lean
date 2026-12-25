module

public import SteklovLean.Realization.Analytic.CompactExteriorSourceExtension
public import SteklovLean.Realization.Analytic.HoleResidualExteriorSource

@[expose] public section

/-! A compactly supported complete physical Source across the hole,
with the correct native residual on the entire admissible exterior end. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_14a6b8db_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem exists_holeResidualGlobalCompactSource {d R : ℝ}
    (hd0 : FilledRange d) (hd : d≤1/2) (t : Ici (filledDoublingA d)) (θ0 : ℝ)
    (hR : 0<R) (hR1 : R≤1) {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0) :
    let S := filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val,θ0)
    let M := (holeGlobalMetricResidualConstant α*R/R^2*‖f‖)/R^(α : ℝ)
    ∃ q : Source ℂ α,
      (∀ s : Icc R 1, ∀ x : {z : ℂ // z∈S ∧ s.val≤‖z‖ ∧ ‖z‖≤2*s.val},
        values q x.val=
          values (holeGlobalUnnormalizedResidualSource hd0 hd t hR s.property.1 s.property.2 hα hα1 f hf)
            (holeAnnularEndInclusion S (hR.trans_le s.property.1) x)) ∧
      (∀ z∈S, R<‖z‖ → values q z=holeGlobalResidualPointValue hd0 hd t θ0 R f z) ∧
      (∀ z∈S, 2≤‖z‖ → values q z=0) ∧
      (∀ z : ℂ, 4≤‖z‖ → values q z=0) ∧
      HasCompactSupport (fun z : ℂ => values q z) ∧
      ‖q‖≤8*max 2 (filledRadialCutoffBound 1)*(max M (max M (2*M/R^(α : ℝ)))) := by
  let S := filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val,θ0)
  obtain ⟨g,hg,hgnative,hgzero,hgn⟩ := exists_holeResidualExteriorSource hd0 hd t θ0 hR hR1 hα hα1 f hf
  obtain ⟨q,he,hzero,hcompact,hqn⟩ := exists_compact_exterior_source_extension hα hα1.le
    {z : ℂ | z∈S ∧ R≤‖z‖} g hgzero
  refine ⟨q,?_,?_,?_,hzero,hcompact,hqn.trans ?_⟩
  · intro s x
    exact (he ⟨x.val,x.property.1,s.property.1.trans x.property.2.1⟩).trans (hg s x)
  · intro z hz hzR
    exact (he ⟨z,hz,hzR.le⟩).trans (hgnative _ hzR)
  · intro z hz hz2
    have hzR : R≤‖z‖ := by linarith
    exact (he ⟨z,hz,hzR⟩).trans (hgzero _ hz2)
  · have h := mul_le_mul_of_nonneg_left hgn (by positivity : 0≤4*max 2 (filledRadialCutoffBound 1))
    have halg (a b : ℝ) : (4*a)*(2*b)=8*a*b := by ring
    exact h.trans_eq (halg _ _)

end Steklov.Realization.Analytic
