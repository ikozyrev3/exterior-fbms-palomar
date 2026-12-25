module

public import SteklovLean.Realization.Analytic.HoleResidualMassBounds
public import SteklovLean.Realization.Analytic.PhysicalSourceFiniteCoverMass

@[expose] public section

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_f42618ba_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem holeResidual_finite_annular_mass_le {ι : Type*} {d R : ℝ}
    (hd0 : FilledRange d) (hd : d≤1/2) (t0 : Ici (filledDoublingA d)) (θ0 : ℝ)
    (hR : 0<R) {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0) (q : Source ℂ α)
    (hq : ∀ s : Icc R 1, ∀ x : {z : ℂ //
        z∈filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val,θ0) ∧
        s.val≤‖z‖ ∧ ‖z‖≤2*s.val}, values q x.val=
      values (holeGlobalUnnormalizedResidualSource hd0 hd t0 hR s.property.1 s.property.2 hα hα1 f hf)
        (holeAnnularEndInclusion _ (hR.trans_le s.property.1) x))
    (t : Finset ι) (s : ι → Icc R 1) :
    (∫ z in ⋃ i∈t, {z : ℂ |
      z∈filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val,θ0) ∧
      (s i).val≤‖z‖ ∧ ‖z‖≤2*(s i).val}, |values q z| ∂volume)≤
      (t.card : ℝ)*(4*Real.pi*holeGlobalMetricResidualConstant α*R*‖f‖) := by
  apply LE.le.trans (physical_source_finite_cover_mass_le q t _ (a := 2) (by
    intro i hi z hz
    simp only [Metric.mem_closedBall,dist_zero_right]
    nlinarith [hz.2.2,(s i).property.2]))
  calc
    _ ≤ ∑ i∈t, (4*Real.pi*holeGlobalMetricResidualConstant α*R*‖f‖) := by
      apply Finset.sum_le_sum
      intro i hi
      exact holeResidual_annular_mass_le hd0 hd t0 θ0 hR (s i).property.1 (s i).property.2 hα hα1 f hf q (hq (s i))
    _ = _ := by
      have hsum (A : ℝ) : (∑ i∈t, A)=(t.card : ℝ)*A := by simp
      exact hsum _

end Steklov.Realization.Analytic
