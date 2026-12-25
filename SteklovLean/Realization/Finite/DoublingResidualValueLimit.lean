module

public import SteklovLean.Realization.Finite.BoundaryForceNeighborhoodRate
public import SteklovLean.Realization.Finite.DoublingHeightBlockLimit

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- The complete original independent residual has the source value rate on
one fixed closed ball of the original constrained input chart. All five
families use the same actual moving-domain witness and the literal M_0 map. -/
theorem polygonDoublingResidual_fixed_ball_source_rate (gamma b : ℕ)
    [NeZero gamma] [NeZero b] :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ v : DoublingInputVariations gamma b, ‖v‖ ≤ r →
        ∃ z : AdmissibleCriticalDoublingCoordinates gamma b d,
          z.1 = polygonDoublingInputChart gamma b v ∧
          ‖criticalDoublingResidualMap d z -
            limitingDoublingResidualMap gamma b (polygonDoublingInputChart gamma b v)‖ ≤
              C*d*Real.log (1/d) := by
  obtain ⟨rh,Ch,hrh,hCh,hheight⟩ := polygonDoublingHeightBlock_fixed_ball_source_rate gamma b
  obtain ⟨rf,Cf,hrf,hCf,hforce⟩ := polygonDoublingFullForce_fixed_ball_source_rate gamma b
  obtain ⟨rb,Cb,hrb,hCb,hboundary⟩ := polygonDoublingBoundaryForce_fixed_ball_source_rate gamma b
  refine ⟨min rh (min rf rb),Ch+Cf+Cb,lt_min hrh (lt_min hrf hrb),by positivity,?_⟩
  have hlog : ∀ᶠ d : ℝ in 𝓝[>] 0, 1 ≤ Real.log (1/d) := by
    have he : ∀ᶠ d : ℝ in 𝓝[>] 0, d < Real.exp (-1) := (eventually_lt_nhds (Real.exp_pos (-1))).filter_mono nhdsWithin_le_nhds
    filter_upwards [he,self_mem_nhdsWithin] with d hd hdpos
    have hd0 : 0 < d := hdpos
    have hinv : Real.exp 1 < 1/d := by
      rw [lt_div_iff₀ hd0]
      have hh := mul_lt_mul_of_pos_left hd (Real.exp_pos 1)
      simpa [← Real.exp_add] using hh
    exact (Real.lt_log_iff_exp_lt (by positivity)).mpr hinv |>.le
  filter_upwards [hheight,hforce,hboundary,self_mem_nhdsWithin,hlog] with d hh hf hb hdpos hL
  intro v hv
  obtain ⟨zh,hzh,hhout⟩ := hh v (hv.trans (min_le_left _ _))
  obtain ⟨zf,hzf,hfout⟩ := hf v (hv.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨zb,hzb,hbout⟩ := hb v (hv.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hef : zf = zh := Subtype.ext (hzf.trans hzh.symm)
  have heb : zb = zh := Subtype.ext (hzb.trans hzh.symm)
  subst zf
  subst zb
  refine ⟨zh,hzh,?_⟩
  have hd0 : 0 < d := hdpos
  have hL0 : 0 ≤ Real.log (1/d) := le_trans (by norm_num) hL
  have hscale : 0 ≤ d*Real.log (1/d) := mul_nonneg hd0.le hL0
  have hH : Ch*d*Real.log (1/d) ≤ (Ch+Cf+Cb)*d*Real.log (1/d) := by
    nlinarith only [mul_nonneg (add_nonneg hCf.le hCb.le) hscale]
  have hF : Cf*d*Real.log (1/d) ≤ (Ch+Cf+Cb)*d*Real.log (1/d) := by
    nlinarith only [mul_nonneg (add_nonneg hCh.le hCb.le) hscale]
  have hB : Cb*d ≤ (Ch+Cf+Cb)*d*Real.log (1/d) := by
    have hx : Cb*d ≤ Cb*d*Real.log (1/d) := by nlinarith only [hL, mul_pos hCb hd0]
    have hy : Cb*d*Real.log (1/d) ≤ (Ch+Cf+Cb)*d*Real.log (1/d) := by
      nlinarith only [mul_nonneg (add_nonneg hCh.le hCf.le) hscale]
    exact hx.trans hy
  have hs : 0 ≤ (Ch+Cf+Cb)*d*Real.log (1/d) := by positivity
  change max ‖(criticalDoublingResidualMap d zh).1 -
      (limitingDoublingResidualMap gamma b (polygonDoublingInputChart gamma b v)).1‖
    (max ‖(criticalDoublingResidualMap d zh).2.1 -
      (limitingDoublingResidualMap gamma b (polygonDoublingInputChart gamma b v)).2.1‖
      (max ‖(criticalDoublingResidualMap d zh).2.2.1 -
        (limitingDoublingResidualMap gamma b (polygonDoublingInputChart gamma b v)).2.2.1‖
        (max ‖(criticalDoublingResidualMap d zh).2.2.2.1 -
          (limitingDoublingResidualMap gamma b (polygonDoublingInputChart gamma b v)).2.2.2.1‖
          ‖(criticalDoublingResidualMap d zh).2.2.2.2 -
          (limitingDoublingResidualMap gamma b (polygonDoublingInputChart gamma b v)).2.2.2.2‖))) ≤ _
  change max _ _ ≤ _ at hhout hfout
  refine max_le ((le_max_left _ _).trans (hhout.trans hH))
    (max_le ((le_max_right _ _).trans (hhout.trans hH))
      (max_le ((le_max_left _ _).trans (hfout.trans hF))
        (max_le ((le_max_right _ _).trans (hfout.trans hF)) ?_)))
  apply (pi_norm_le_iff_of_nonneg hs).mpr
  intro j
  simp only [Pi.sub_apply,Real.norm_eq_abs]
  exact (hbout j).trans hB


end SteklovLean.Realization.Finite


