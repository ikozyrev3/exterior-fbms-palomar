module

public import SteklovLean.Realization.Analytic.ExteriorRadialHolderBound
public import SteklovLean.Realization.Analytic.Holder.CutoffRestrictionNorm
public import SteklovLean.Realization.Analytic.Holder.QuotientHolderBound
public import SteklovLean.Realization.Analytic.HoleResidualAllScaleGluing

@[expose] public section

/-! Sharp scale-R control of the entire actual exterior residual, keeping
its value supremum separate from its Holder seminorm. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_681fab56_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem holeGlobalUnnormalizedResidualSource_uniform_scaled_bound {d R s : ℝ}
    (hd0 : FilledRange d) (hd : d≤1/2) (t : Ici (filledDoublingA d))
    (hR : 0<R) (hs : R≤s) (hs1 : s≤1) {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0) :
    sourceScaledHolderNorm s (holeGlobalUnnormalizedResidualSource hd0 hd t hR hs hs1 hα hα1 f hf)≤
      holeGlobalMetricResidualConstant α*R/R^2*‖f‖ := by
  apply (holeGlobalUnnormalizedResidualSource_scaled_norm_le hd0 hd t hR hs hs1 hα hα1 f hf).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg f)
  apply div_le_div_of_nonneg_left
  · exact mul_nonneg (holeGlobalMetricResidualConstant_nonneg hα) hR.le
  · positivity
  · have hs0 := hR.trans_le hs
    nlinarith

theorem holeResidual_exterior_scaled_norm_le {d R : ℝ}
    (hd0 : FilledRange d) (hd : d≤1/2) (t : Ici (filledDoublingA d)) (θ0 : ℝ)
    (hR : 0<R) (hR1 : R≤1) {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0) (q : Source ℂ α)
    (hq : ∀ s : Icc R 1, ∀ x : {z : ℂ //
        z∈filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val,θ0) ∧
        s.val≤‖z‖ ∧ ‖z‖≤2*s.val}, values q x.val=
      values (holeGlobalUnnormalizedResidualSource hd0 hd t hR s.property.1 s.property.2 hα hα1 f hf)
        (holeAnnularEndInclusion _ (hR.trans_le s.property.1) x))
    (hz : ∀ z∈filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val,θ0),
      2≤‖z‖ → values q z=0) :
    sourceScaledHolderNorm R (sourceRestriction {z : ℂ |
      z∈filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val,θ0) ∧ R≤‖z‖} q)≤
      5*(holeGlobalMetricResidualConstant α*R/R^2*‖f‖) := by
  let S := filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val,θ0)
  let M := holeGlobalMetricResidualConstant α*R/R^2*‖f‖
  let K := M/R^(α : ℝ)
  have hM : 0≤M := mul_nonneg (div_nonneg (mul_nonneg (holeGlobalMetricResidualConstant_nonneg hα) hR.le)
    (sq_nonneg R)) (norm_nonneg f)
  have hK : 0≤K := div_nonneg hM (Real.rpow_nonneg hR.le _)
  have hv : ∀ x∈S, R≤‖x‖ → ‖x‖≤2*(1:ℝ) → |values q x|≤M := by
    intro x hx hx0 hx1
    let s : Icc R 1 := ⟨max R (‖x‖/2),le_max_left _ _,max_le hR1 (by linarith)⟩
    have hslo : s.val≤‖x‖ := max_le hx0 (by linarith [norm_nonneg x])
    have hshi : ‖x‖≤2*s.val := by
      have h := le_max_right R (‖x‖/2)
      change ‖x‖≤2*max R (‖x‖/2)
      linarith
    rw [hq s ⟨x,hx,hslo,hshi⟩]
    exact (abs_values_le_sourceScaledHolderNorm (hR.trans_le s.property.1).le _ _).trans
      (holeGlobalUnnormalizedResidualSource_uniform_scaled_bound hd0 hd t hR s.property.1 s.property.2 hα hα1 f hf)
  have hl : ∀ s, R≤s → s≤1 → ∀ x∈S, s≤‖x‖ → ‖x‖≤2*s →
      ∀ y∈S, s≤‖y‖ → ‖y‖≤2*s → |values q x-values q y|≤K*dist x y^(α : ℝ) := by
    intro s hs0 hs1 x hx hx0 hx1 y hy hy0 hy1
    rw [hq ⟨s,hs0,hs1⟩ ⟨x,hx,hx0,hx1⟩,hq ⟨s,hs0,hs1⟩ ⟨y,hy,hy0,hy1⟩]
    exact (values_holder_bound _ _ _).trans (mul_le_mul_of_nonneg_right
      (holeGlobalUnnormalizedResidualSource_uniform_norm_le hd0 hd t hR hs0 hs1 hα hα1 f hf)
      (Real.rpow_nonneg dist_nonneg _))
  let g := sourceRestriction {z : ℂ | z∈S ∧ R≤‖z‖} q
  have hgv : ‖values g‖≤M := by
    apply (BoundedContinuousFunction.norm_le hM).mpr
    intro x
    change |values q x.val|≤M
    by_cases hx : ‖x.val‖≤2
    · exact hv x.val x.property.1 x.property.2 (by simpa using hx)
    · rw [hz x.val x.property.1 (le_of_not_ge hx),abs_zero]; exact hM
  have hk := filledDoublingScale_pos hd0 hd t.property
  have hgq : ‖quotient g‖≤2*max K (2*M/R^(α : ℝ)) := by
    apply norm_quotient_le_of_holder_bound _ (by positivity)
    intro x y
    exact exterior_radial_holder_bound
      (convex_filledDoublingComplexEndDomain hk (t.val,θ0))
      (zero_mem_filledDoublingComplexEndDomain hk (t.val,θ0) t.property)
      hR hR1 hM hK hα1.le (values q) hv hl hz x.property.1 x.property.2 y.property.1 y.property.2
  have hm : max K (2*M/R^(α : ℝ))=2*M/R^(α : ℝ) := max_eq_right
    (div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg hR.le _))
  rw [hm] at hgq
  have halg (A P : ℝ) (hP : P≠0) : A+P*(2*(2*A/P))=5*A := by field_simp; ring
  rw [sourceScaledHolderNorm_eq]
  exact (add_le_add hgv (mul_le_mul_of_nonneg_left hgq (Real.rpow_nonneg hR.le _))).trans_eq
    (halg M (R^(α : ℝ)) (Real.rpow_pos_of_pos hR _).ne')

end Steklov.Realization.Analytic
