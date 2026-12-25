module

public import SteklovLean.Realization.Finite.BoundaryHeightNeighborhoodRate
public import SteklovLean.Realization.Finite.FullHeightResidualRate

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Literal independent height output in its ORIGINAL standard product/Pi norm. -/
def doublingHeightOutput {gamma b : ℕ} [NeZero gamma] [NeZero b]
    (q : IndependentDoublingResiduals gamma b) :
    (EvenReflectionIndex gamma → ℝ) × (EvenReflectionIndex b → ℝ) := (q.1,q.2.1)

/-- The ENTIRE actual height block has the precise source rate in the
original output norm on ONE fixed positive-radius original input ball.
The original moving admissible carrier is nonempty for every ball point. -/
theorem polygonDoublingHeightBlock_fixed_ball_source_rate (gamma b : ℕ)
    [NeZero gamma] [NeZero b] :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ v : DoublingInputVariations gamma b, ‖v‖ ≤ r →
        ∃ z : AdmissibleCriticalDoublingCoordinates gamma b d,
          z.1 = polygonDoublingInputChart gamma b v ∧
          ‖doublingHeightOutput (criticalDoublingResidualMap d z)-
            doublingHeightOutput (limitingDoublingResidualMap gamma b (polygonDoublingInputChart gamma b v))‖ ≤
              C*d*Real.log (1/d) := by
  obtain ⟨rf,Cf,hrf,hCf,hfull⟩ := polygonDoublingFullHeight_fixed_ball_source_rate gamma b
  obtain ⟨rb,Cb,hrb,hCb,hboundary⟩ := polygonDoublingBoundaryHeight_fixed_ball_source_rate gamma b
  refine ⟨min rf rb,Cf+Cb,lt_min hrf hrb,add_pos hCf hCb,?_⟩
  filter_upwards [hfull,hboundary,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
      with d hf hb hdpos hd1
  intro v hv
  obtain ⟨zf,hzf,hfout⟩ := hf v (hv.trans (min_le_left _ _))
  obtain ⟨zb,hzb,hbout⟩ := hb v (hv.trans (min_le_right _ _))
  have he : zb = zf := Subtype.ext (hzb.trans hzf.symm)
  subst zb
  refine ⟨zf,hzf,?_⟩
  have hd : 0 < d := hdpos
  have hL : 0 ≤ Real.log (1/d) := Real.log_nonneg (by
    apply (le_div_iff₀ hd).mpr
    linarith)
  have hs : 0 ≤ (Cf+Cb)*d*Real.log (1/d) := by positivity
  change ‖((criticalDoublingResidualMap d zf).1-
      (limitingDoublingResidualMap gamma b (polygonDoublingInputChart gamma b v)).1,
    (criticalDoublingResidualMap d zf).2.1-
      (limitingDoublingResidualMap gamma b (polygonDoublingInputChart gamma b v)).2.1)‖ ≤ _
  rw [Prod.norm_def]
  apply max_le
  · apply (pi_norm_le_iff_of_nonneg hs).mpr
    intro i
    simp only [Pi.sub_apply,Real.norm_eq_abs]
    exact (hfout i).trans (by nlinarith [mul_nonneg (mul_nonneg hCb.le hd.le) hL])
  · apply (pi_norm_le_iff_of_nonneg hs).mpr
    intro j
    simp only [Pi.sub_apply,Real.norm_eq_abs]
    exact (hbout j).trans (by nlinarith [mul_nonneg (mul_nonneg hCf.le hd.le) hL])


end SteklovLean.Realization.Finite


