module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-! # Joint smoothness survives integration over a compact real parameter set -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff
namespace SteklovLean.CompactParameterSmoothIntegral

universe u
variable {H W : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [FiniteDimensional ℝ H] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

omit [CompleteSpace W] in
/-- Differentiate the actual integral. The local integrable bound is constructed
from the joint derivative on a compact product, rather than supplied as an input. -/
theorem hasFDerivAt_integral {K : Set ℝ} (hK : IsCompact K)
    {F : H × ℝ → W} (hF : ContDiff ℝ ∞ F) (x₀ : H) :
    HasFDerivAt (fun x ↦ ∫ s in K, F (x,s))
      (∫ s in K, (fderiv ℝ F (x₀,s)).comp (ContinuousLinearMap.inl ℝ H ℝ)) x₀ := by
  let G : H × ℝ → H →L[ℝ] W :=
    fun p ↦ (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ H ℝ)
  have hG : ContDiff ℝ ∞ G :=
    (hF.fderiv_right (by simp)).clm_comp contDiff_const
  have hslice : ∀ s x, HasFDerivAt (fun y ↦ F (y,s)) (G (x,s)) x := by
    intro s x
    have hi : HasFDerivAt (fun y : H ↦ (y,s)) (ContinuousLinearMap.inl ℝ H ℝ) x := by
      simpa using ((ContinuousLinearMap.inl ℝ H ℝ).hasFDerivAt (x := x)).add_const (0,s)
    exact (hF.differentiable (by simp) (x,s)).hasFDerivAt.comp x hi
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x₀ (1:ℝ)).prod hK).exists_bound_of_continuousOn
    hG.continuous.continuousOn
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume.restrict K) (s := ball x₀ 1)
    (F' := fun x s ↦ G (x,s)) (bound := fun _ ↦ C) (ball_mem_nhds _ zero_lt_one)
  · exact Filter.Eventually.of_forall fun x ↦
      (hF.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (hF.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hK
  · exact (hG.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hK.measurableSet] with s hs
    intro x hx
    exact hC (x,s) ⟨ball_subset_closedBall hx,hs⟩
  · exact continuousOn_const.integrableOn_compact hK
  · exact Filter.Eventually.of_forall fun s x _ ↦ hslice s x

/-- All finite smoothness orders, uniformly for arbitrary Banach-valued
integrands. The induction applies to the genuine continuous-linear derivative. -/
theorem contDiff_integral_nat (n : ℕ) {K : Set ℝ} (hK : IsCompact K) :
    ∀ {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      {F : H × ℝ → V}, ContDiff ℝ ∞ F →
      ContDiff ℝ n (fun x ↦ ∫ s in K, F (x,s)) := by
  induction n with
  | zero =>
    intro V _ _ _ F hF
    rw [show ((0:ℕ):ℕ∞ω)=0 from rfl, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x ↦
      (hasFDerivAt_integral hK hF x).continuousAt
  | succ n ih =>
    intro V _ _ _ F hF
    let G : H × ℝ → H →L[ℝ] V :=
      fun p ↦ (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ H ℝ)
    have hG : ContDiff ℝ ∞ G :=
      (hF.fderiv_right (by simp)).clm_comp contDiff_const
    have hd : ∀ x, HasFDerivAt (fun x ↦ ∫ s in K, F (x,s))
        (∫ s in K, G (x,s)) x := hasFDerivAt_integral hK hF
    have heq : fderiv ℝ (fun x ↦ ∫ s in K, F (x,s)) =
        fun x ↦ ∫ s in K, G (x,s) := funext fun x ↦ (hd x).fderiv
    rw [show ((n+1:ℕ):ℕ∞ω)=(n:ℕ∞ω)+1 from by simp, contDiff_succ_iff_fderiv]
    refine ⟨fun x ↦ (hd x).differentiableAt,by simp,?_⟩
    rw [heq]
    exact ih hG

/-- Joint infinite smoothness of the actual compact-parameter integral. -/
theorem contDiff_integral {K : Set ℝ} (hK : IsCompact K)
    {F : H × ℝ → W} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun x ↦ ∫ s in K, F (x,s)) := by
  apply contDiff_infty.mpr
  intro n
  exact contDiff_integral_nat n hK hF

end SteklovLean.CompactParameterSmoothIntegral


