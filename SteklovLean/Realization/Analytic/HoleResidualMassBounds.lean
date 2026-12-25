module

public import SteklovLean.Realization.Analytic.HoleResidualLocalScaledNorm
public import SteklovLean.Realization.Analytic.PhysicalSourceMass

@[expose] public section

/-! Euclidean area mass estimates for the constructed actual residual:
O(R) inside the hole and O(R) on each admissible annulus. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_d4080cc5_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem physical_source_inverse_radius_mass_le {α : ℝ≥0} (q : Source ℂ α)
    {R C N : ℝ} (hR : 0<R) (hC : 0≤C) (hN : 0≤N) {D : Set ℂ}
    (hD : D⊆Metric.closedBall (0:ℂ) R) (hq : ∀ z∈D, |values q z|≤(C/R)*N) :
    (∫ z in D, |values q z| ∂volume)≤Real.pi*C*R*N := by
  have hb := physical_source_mass_le q hR.le (mul_nonneg (div_nonneg hC hR.le) hN) hD hq
  have halg (c n : ℝ) : ((c/R)*n)*(Real.pi*R^2)=Real.pi*c*R*n := by
    field_simp [hR.ne']
    <;> ring
  exact hb.trans_eq (halg C N)

theorem holeResidual_annular_mass_le {d R s : ℝ}
    (hd0 : FilledRange d) (hd : d≤1/2) (t : Ici (filledDoublingA d)) (θ0 : ℝ)
    (hR : 0<R) (hs : R≤s) (hs1 : s≤1) {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0) (q : Source ℂ α)
    (hq : ∀ x : {z : ℂ // z∈filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val,θ0) ∧
        s≤‖z‖ ∧ ‖z‖≤2*s}, values q x.val=
      values (holeGlobalUnnormalizedResidualSource hd0 hd t hR hs hs1 hα hα1 f hf)
        (holeAnnularEndInclusion _ (hR.trans_le hs) x)) :
    (∫ z in {z : ℂ | z∈filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val,θ0) ∧
      s≤‖z‖ ∧ ‖z‖≤2*s}, |values q z| ∂volume)≤4*Real.pi*holeGlobalMetricResidualConstant α*R*‖f‖ := by
  have hs0 := hR.trans_le hs
  have hC := holeGlobalMetricResidualConstant_nonneg hα
  have hsub : {z : ℂ | z∈filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val,θ0) ∧
      s≤‖z‖ ∧ ‖z‖≤2*s}⊆Metric.closedBall (0:ℂ) (2*s) := by
    intro z hz
    simpa only [Metric.mem_closedBall,dist_zero_right] using hz.2.2
  have hb := physical_source_mass_le q (by positivity : 0≤2*s)
    (mul_nonneg (div_nonneg (mul_nonneg hC hR.le) (sq_nonneg s)) (norm_nonneg f)) hsub (by
      intro z hz
      exact holeResidual_annular_point_bound hd0 hd t θ0 hR hs hs1 hα hα1 f hf q hq ⟨z,hz⟩)
  have halg (c n : ℝ) : ((c*R/s^2)*n)*(Real.pi*(2*s)^2)=4*Real.pi*c*R*n := by
    field_simp [hs0.ne']
    <;> ring
  exact hb.trans_eq (halg _ _)

end Steklov.Realization.Analytic
