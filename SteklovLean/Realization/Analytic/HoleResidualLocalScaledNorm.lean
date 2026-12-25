module

public import SteklovLean.Realization.Analytic.FilledDoublingPhysicalEndConvex
public import SteklovLean.Realization.Analytic.Holder.CutoffRestrictionNorm
public import SteklovLean.Realization.Analytic.Holder.NonexpandingScaledNorm
public import SteklovLean.Realization.Analytic.HoleGlobalUnnormalizedResidualSource
public import SteklovLean.Realization.Analytic.HoleResidualEndPairGluing

@[expose] public section

/-! The assembled Source retains the sharp scale-dependent annular
bounds, independently of its coarser raw global Holder norm. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_0e4b7e78_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem holeAnnularEndSource_scaled_norm_le (S : Set ℂ) {s : ℝ} (hs : 0<s)
    {α : ℝ≥0} (u : Source (HolePhysicalAnnulus s) α) :
    sourceScaledHolderNorm s (holeAnnularEndSource S hs u)≤sourceScaledHolderNorm s u :=
  nonexpandingSourcePullback_scaled_norm_le _ _ _ hs.le

theorem holeResidual_annular_scaled_norm_le {d R s : ℝ}
    (hd0 : FilledRange d) (hd : d≤1/2) (t : Ici (filledDoublingA d)) (θ0 : ℝ)
    (hR : 0<R) (hs : R≤s) (hs1 : s≤1) {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0)
    (q : Source ℂ α)
    (hq : ∀ x : {z : ℂ // z∈filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val,θ0) ∧
        s≤‖z‖ ∧ ‖z‖≤2*s}, values q x.val=
      values (holeGlobalUnnormalizedResidualSource hd0 hd t hR hs hs1 hα hα1 f hf)
        (holeAnnularEndInclusion _ (hR.trans_le hs) x)) :
    sourceScaledHolderNorm s (s^2 • sourceRestriction
      {z : ℂ | z∈filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val,θ0) ∧
        s≤‖z‖ ∧ ‖z‖≤2*s} q)≤holeGlobalMetricResidualConstant α*R*‖f‖ := by
  let S := filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val,θ0)
  have he : sourceRestriction {z : ℂ | z∈S ∧ s≤‖z‖ ∧ ‖z‖≤2*s} q=
      holeAnnularEndSource S (hR.trans_le hs)
        (holeGlobalUnnormalizedResidualSource hd0 hd t hR hs hs1 hα hα1 f hf) :=
    source_ext hq
  rw [he,sourceScaledHolderNorm_smul,abs_of_pos (pow_pos (hR.trans_le hs) 2)]
  have hb := (holeAnnularEndSource_scaled_norm_le S (hR.trans_le hs) _).trans
    (holeGlobalUnnormalizedResidualSource_scaled_norm_le hd0 hd t hR hs hs1 hα hα1 f hf)
  have halg (A N : ℝ) : s^2*((A*R/s^2)*N)=A*R*N := by
    field_simp [(hR.trans_le hs).ne']
  exact (mul_le_mul_of_nonneg_left hb (sq_nonneg s)).trans_eq (halg _ _)

theorem holeResidual_annular_point_bound {d R s : ℝ}
    (hd0 : FilledRange d) (hd : d≤1/2) (t : Ici (filledDoublingA d)) (θ0 : ℝ)
    (hR : 0<R) (hs : R≤s) (hs1 : s≤1) {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0)
    (q : Source ℂ α)
    (hq : ∀ x : {z : ℂ // z∈filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val,θ0) ∧
        s≤‖z‖ ∧ ‖z‖≤2*s}, values q x.val=
      values (holeGlobalUnnormalizedResidualSource hd0 hd t hR hs hs1 hα hα1 f hf)
        (holeAnnularEndInclusion _ (hR.trans_le hs) x))
    (x : {z : ℂ // z∈filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val,θ0) ∧
        s≤‖z‖ ∧ ‖z‖≤2*s}) :
    |values q x.val|≤(holeGlobalMetricResidualConstant α*R/s^2)*‖f‖ := by
  rw [hq x]
  exact (abs_values_le_sourceScaledHolderNorm (hR.trans_le hs).le _ _).trans
    (holeGlobalUnnormalizedResidualSource_scaled_norm_le hd0 hd t hR hs hs1 hα hα1 f hf)

end Steklov.Realization.Analytic
