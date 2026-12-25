module

public import SteklovLean.Realization.Analytic.HalfSheetAssembly
public import SteklovLean.Realization.Analytic.LiftCornerCondition

@[expose] public section

/-! The lifts are radially differentiable up to the half cuts, by their bounds in log-polar coordinates. -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_1c54b39a_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem cutDifferentiable_of_patch {α : ℝ≥0} {d θ1 R r1 M : ℝ} {D : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ}
    (hk : 0 < filledDoublingScale d (filledDoublingA d)) (hR : 0 < R) (hr1 : R < r1)
    (hu : PatchC2Bound α D (fun z => u (centrePolar (filledDoublingA d) θ1 z)) M)
    (hD : ∀ r, R ≤ r → r < r1 → ∀ x : NeckHalfAngle,
      (-Real.log (r / filledDoublingScale d (filledDoublingA d)), x.val) ∈ D) :
    CutDifferentiable d θ1 R u := by
  intro x
  obtain ⟨G, hG, -, -⟩ := hu
  set k := filledDoublingScale d (filledDoublingA d) with hkdef
  let c : ℝ → ℝ × ℝ := fun r => (-Real.log (r / k), x.val)
  have hc : DifferentiableAt ℝ c R :=
    (((differentiableAt_id.div_const k).log (div_pos hR hk).ne').neg).prodMk (differentiableAt_const _)
  have h1 : DifferentiableWithinAt ℝ (fun r => G 0 (c r)) (Ico R r1) R :=
    ((hG.2.1 _ (hD R le_rfl hr1 x)).differentiableWithinAt).comp R hc.differentiableWithinAt
      (fun r hr => hD r hr.1 hr.2 x)
  have h2 : DifferentiableWithinAt ℝ (fun r => G 0 (c r)) (Ici R) R :=
    h1.mono_of_mem_nhdsWithin (Ico_mem_nhdsGE hr1)
  refine h2.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [Ico_mem_nhdsGE hr1] with r hr
    rw [hG.1 _ (hD r hr.1 hr.2 x)]
    exact congrArg u (filledPhysicalRadialCurve_eq_centrePolar hk (hR.trans_le hr.1) _ _ _)
  · rw [hG.1 _ (hD R le_rfl hr1 x)]
    exact congrArg u (filledPhysicalRadialCurve_eq_centrePolar hk hR _ _ _)

/-- At the own cut. -/
theorem lift_own_cutDifferentiable {α : ℝ≥0} {d θ0 R κ M : ℝ} {u : ℝ × ℝ → ℝ}
    (hk : 0 < filledDoublingScale d (filledDoublingA d)) (hR : 0 < R) (hRκ : R < κ)
    (hb : PatchC2Bound α (liftAnnulus (filledDoublingScale d (filledDoublingA d)) R κ)
      (fun z => u (centrePolar (filledDoublingA d) θ0 z)) M) : CutDifferentiable d θ0 R u := by
  refine cutDifferentiable_of_patch hk hR hRκ hb fun r hr hr2 x => ?_
  have he : filledDoublingScale d (filledDoublingA d) *
      Real.exp (-(-Real.log (r / filledDoublingScale d (filledDoublingA d)))) = r := by
    rw [neg_neg, Real.exp_log (div_pos (hR.trans_le hr) hk), mul_div_cancel₀ r hk.ne']
  exact ⟨Real.cos_nonneg_of_mem_Icc x.property, hr.trans_eq he.symm, he.trans_le hr2.le⟩

/-- At the other cuts. -/
theorem lift_other_cutDifferentiable {α : ℝ≥0} {d g θ1 R M : ℝ} {u : ℝ × ℝ → ℝ}
    (hk : 1 / 2 ≤ filledDoublingScale d (filledDoublingA d)) (hR : 0 < R) (hRg : 8 * R < g)
    (hb : OtherCentreBound α d g (filledDoublingA d) θ1 u M) : CutDifferentiable d θ1 R u := by
  have hk0 : 0 < filledDoublingScale d (filledDoublingA d) := by linarith
  refine cutDifferentiable_of_patch (r1 := g / 8) hk0 hR (by linarith) hb fun r hr hr2 x => ⟨?_, ?_⟩
  · change filledDoublingA d ≤ filledDoublingA d + Real.exp _ * Real.cos x.val
    exact le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc x.property))
  · change Real.exp (-(-Real.log (r / filledDoublingScale d (filledDoublingA d)))) ≤ g / 4
    rw [neg_neg, Real.exp_log (div_pos (hR.trans_le hr) hk0), div_le_iff₀ hk0]
    nlinarith

end Steklov.Realization.Analytic
