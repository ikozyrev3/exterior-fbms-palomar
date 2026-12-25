module

public import SteklovLean.Realization.Analytic.AnnularZeroHolderExtension
public import SteklovLean.Realization.Analytic.CutoffHessianSupportBoundary
public import SteklovLean.Realization.Analytic.CutoffTransitionHessianHolder

@[expose] public section

/-! Actual cutoff Hessian Holder decay for all pairs outside the unit
circle, including pairs crossing its outer support boundary. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_d645e573_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem holeFixedCutoff_exterior_unit_hessian_holder :
    ∃ K : ℝ, 0≤K ∧ ∀ {R : ℝ}, 0<R → 2*R<1 →
      ∀ {α : ℝ≥0}, 0<(α : ℝ) → (α : ℝ)<1 →
      ∀ f : CircleC2Jet α, (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0 →
      ∀ p q : ℂ, 1≤‖p‖ → 1≤‖q‖ →
      ‖holeFixedCutoffClosedHessian R f (Complex.equivRealProdCLM p)-
        holeFixedCutoffClosedHessian R f (Complex.equivRealProdCLM q)‖≤
        K*(1+Real.pi^(α : ℝ))*poissonC2HolderConstant α*R*‖f‖*dist p q^(α : ℝ) := by
  obtain ⟨K,hK,hholder⟩ := holeFixedCutoff_transition_hessian_holder
  refine ⟨K,hK,?_⟩
  intro R hR hsmall α hα hα1 f hf
  let F := fun z : ℂ => holeFixedCutoffClosedHessian R f (Complex.equivRealProdCLM z)
  have hP : 0≤poissonC2HolderConstant α :=
    (norm_nonneg _).trans (norm_poissonC2HolderCLM_le hα hα1)
  apply annular_zero_holder_extension F (by positivity)
  · intro z hz
    by_cases hgt : 2<‖z‖
    · exact holeFixedCutoffClosedHessian_zero_outside (by linarith : R<1) f _
        (by simpa only [ContinuousLinearEquiv.symm_apply_apply] using hgt)
    · have he : ‖z‖=2 := le_antisymm (le_of_not_gt hgt) hz
      exact holeFixedCutoffClosedHessian_zero_boundary hR (by linarith : R<1) f _
        (by simpa only [ContinuousLinearEquiv.symm_apply_apply] using he)
  · intro p q hp0 hp1 hq0 hq1
    let r : HoleClosedRadialInterval := ⟨‖p‖,hp0,hp1⟩
    let s : HoleClosedRadialInterval := ⟨‖q‖,hq0,hq1⟩
    have hep : realPolarPoint r.val p.arg=Complex.equivRealProdCLM p := by
      apply Prod.ext
      · exact Complex.norm_mul_cos_arg p
      · exact Complex.norm_mul_sin_arg p
    have heq : realPolarPoint s.val q.arg=Complex.equivRealProdCLM q := by
      apply Prod.ext
      · exact Complex.norm_mul_cos_arg q
      · exact Complex.norm_mul_sin_arg q
    have hd : dist (holePhysicalAnnulusHomeomorph (by norm_num : (0:ℝ)<1) (r,(p.arg : AddCircle (2*Real.pi))))
        (holePhysicalAnnulusHomeomorph (by norm_num : (0:ℝ)<1) (s,(q.arg : AddCircle (2*Real.pi))))=dist p q := by
      rw [Subtype.dist_eq,holePhysicalAnnulusPoint_eq_encodeScaledPolar,
        holePhysicalAnnulusPoint_eq_encodeScaledPolar]
      simp only [one_smul,hep,heq,ContinuousLinearEquiv.symm_apply_apply]
    have hh := hholder hR hsmall hα hα1 f hf r s p.arg q.arg
    rw [hep,heq,hd] at hh
    exact hh

end Steklov.Realization.Analytic
