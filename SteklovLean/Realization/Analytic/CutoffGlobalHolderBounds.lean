module

public import SteklovLean.Realization.Analytic.CompactSmoothHolderBounds
public import SteklovLean.Realization.Analytic.CutoffCartesianProductHessian

@[expose] public section

/-! Genuine global smoothness and compact support yield one fixed Holder
constant for the actual cutoff, gradient, and Cartesian Hessian. -/
noncomputable section
open scoped NNReal ContDiff Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter

theorem contDiff_holeCartesianCutoffMultiplier : ContDiff ℝ ∞ holeCartesianCutoffMultiplier := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : Complex.equivRealProdCLM.symm p=0
  · have hc : Continuous (fun q : ℝ×ℝ => ‖Complex.equivRealProdCLM.symm q‖) :=
      Complex.equivRealProdCLM.symm.continuous.norm
    have hsmall : ‖Complex.equivRealProdCLM.symm p‖<1 := by rw [hp,norm_zero]; norm_num
    have he : holeCartesianCutoffMultiplier =ᶠ[𝓝 p] (fun _ => (1:ℝ)) := by
      filter_upwards [hc.continuousAt.eventually_lt_const hsmall] with q hq
      unfold holeCartesianCutoffMultiplier
      apply filledRadialCutoffProfile.one_of_mem_closedBall
      simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _),
        filledRadialCutoffProfile] using hq.le
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact (filledRadialCutoffProfile.contDiff : ContDiff ℝ ∞ _).contDiffAt.comp p
      ((contDiffAt_norm ℝ hp).comp p Complex.equivRealProdCLM.symm.contDiff.contDiffAt)

theorem hasCompactSupport_holeCartesianCutoffMultiplier : HasCompactSupport holeCartesianCutoffMultiplier := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : ℝ×ℝ) 2)
  intro p hp
  have hp' : 2<‖p‖ := by simpa only [Metric.mem_closedBall,dist_zero_right,not_le] using hp
  have he : ‖p‖≤‖Complex.equivRealProdCLM.symm p‖ :=
    Complex.equivRealProd_apply_le (Complex.equivRealProdCLM.symm p)
  unfold holeCartesianCutoffMultiplier
  apply filledRadialCutoffProfile.zero_of_le_dist
  simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _),filledRadialCutoffProfile] using hp'.le.trans he

theorem holeCartesianCutoff_global_holder_bounds :
    ∃ B : ℝ, 0≤B ∧
      (∀ p, |holeCartesianCutoffMultiplier p|≤B ∧
        ‖fderiv ℝ holeCartesianCutoffMultiplier p‖≤B ∧
        ‖fderiv ℝ (fderiv ℝ holeCartesianCutoffMultiplier) p‖≤B) ∧
      ∀ (α : ℝ≥0), (α : ℝ)≤1 → ∀ p q,
        |holeCartesianCutoffMultiplier p-holeCartesianCutoffMultiplier q|≤B*dist p q^(α : ℝ) ∧
        ‖fderiv ℝ holeCartesianCutoffMultiplier p-fderiv ℝ holeCartesianCutoffMultiplier q‖≤B*dist p q^(α : ℝ) ∧
        ‖fderiv ℝ (fderiv ℝ holeCartesianCutoffMultiplier) p-
          fderiv ℝ (fderiv ℝ holeCartesianCutoffMultiplier) q‖≤B*dist p q^(α : ℝ) := by
  have hc := contDiff_holeCartesianCutoffMultiplier
  have hs := hasCompactSupport_holeCartesianCutoffMultiplier
  have hD : ContDiff ℝ 2 (fderiv ℝ holeCartesianCutoffMultiplier) := hc.fderiv_right (by simp)
  have hH : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ holeCartesianCutoffMultiplier)) :=
    hD.fderiv_right (by norm_num)
  obtain ⟨B0,hB0,h0,h0α⟩ := compact_c1_global_holder_bounds (hc.of_le (by simp : (1:ℕ∞ω)≤∞)) hs
  obtain ⟨B1,hB1,h1,h1α⟩ := compact_c1_global_holder_bounds (hD.of_le (by norm_num : (1:ℕ∞ω)≤2)) (hs.fderiv (𝕜 := ℝ))
  obtain ⟨B2,hB2,h2,h2α⟩ := compact_c1_global_holder_bounds hH ((hs.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ))
  let M := max B0 (max B1 B2)
  have hM : 0≤M := hB0.trans (le_max_left _ _)
  have hm0 : B0≤M := le_max_left _ _
  have hm1 : B1≤M := (le_max_left _ _).trans (le_max_right _ _)
  have hm2 : B2≤M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨2*M,by positivity,?_,?_⟩
  · intro p
    exact ⟨(h0 p).trans (by linarith), (h1 p).trans (by linarith), (h2 p).trans (by linarith)⟩
  · intro α hα1 p q
    refine ⟨(h0α α hα1 p q).trans ?_,(h1α α hα1 p q).trans ?_,(h2α α hα1 p q).trans ?_⟩
    all_goals gcongr <;> assumption

end Steklov.Realization.Analytic
