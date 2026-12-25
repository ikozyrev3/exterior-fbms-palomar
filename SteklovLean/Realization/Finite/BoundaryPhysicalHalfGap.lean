module

public import SteklovLean.Realization.Finite.BoundaryBaseChordComparison
public import SteklovLean.Realization.Finite.BoundaryChartVerticalError

@[expose] public section

noncomputable section
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
open Set Filter Asymptotics
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- The literal marked horizontal chart differs quadratically from its
original conformal linearization. -/
theorem nativeBoundaryHorizontal_linear_quadratic {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    (fun w : ℝ × ℝ => nativeBoundaryHorizontal c θ w - c • w)
      =O[𝓝 (0,0)] (fun w => ‖w‖^2) := by
  let q : ℝ × ℝ := (Real.artanh c, θ)
  let H := articleHorizontalProjection (articleAnnulusVerticalParam c θ)
  have hH : ContDiffAt ℝ 2 H q := by
    exact ((articleAnnulusVerticalParam_contDiffAt hc hc1 θ).fst).of_le (by simp)
  have hH0 : H q = 0 := by
    simp [H,q,articleHorizontalProjection,articleAnnulusVerticalParam,
      articleAnnulusVerticalCoordinates,articleActualAnnulusChart_center hc hc1]
  have hd : fderiv ℝ H q = c • ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
    (articleAnnulusVerticalParam_horizontal_hasFDerivAt hc hc1 θ).fderiv
  have ht := vector_chart_quadratic_taylor hH
  rw [hH0,hd] at ht
  simp only [sub_zero] at ht
  have hshift : Tendsto (fun w : ℝ × ℝ => q+w) (𝓝 0) (𝓝 q) := by
    have h : Continuous (fun w : ℝ × ℝ => q+w) := by fun_prop
    simpa using h.continuousAt.tendsto (x := (0 : ℝ × ℝ))
  have hh := ht.comp_tendsto hshift
  convert hh using 1 <;> ext w <;> cases w <;>
    simp [nativeBoundaryHorizontal,H,q]


/-- Near the marked point the true spherical horizontal chart takes the
open annulus side into the open physical half-plane. -/
theorem nativeBoundaryHorizontal_interior_pos {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 0, 0 < w.1 → 0 < (nativeBoundaryHorizontal c θ w).1 := by
  have hpos : Continuous (fun w : ℝ × ℝ =>
      annulusPosition c (Real.artanh c+w.1) (θ+w.2)) := by
    have h : ContDiff ℝ ∞ (fun w : ℝ × ℝ =>
        annulusPosition c (Real.artanh c+w.1) (θ+w.2)) := by
      apply (contDiff_piLp 2).2
      intro i
      fin_cases i <;> simp [annulusPosition,annulusCoordinates,annulusRadius,annulusHeight] <;> fun_prop
    exact h.continuous
  have hcont : ContinuousAt (fun w : ℝ × ℝ =>
      ‖(articleAnnulusHalfCenterFrame c θ 0).symm
        (annulusPosition c (Real.artanh c+w.1) (θ+w.2)) - sphereChartXAxis‖) 0 := by
    exact (((articleAnnulusHalfCenterFrame c θ 0).symm.toAffineIsometry.toContinuousAffineMap.continuous.comp hpos).sub continuous_const).norm.continuousAt
  have hnear : ∀ᶠ w : ℝ × ℝ in 𝓝 0,
      ‖(articleAnnulusHalfCenterFrame c θ 0).symm
        (annulusPosition c (Real.artanh c+w.1) (θ+w.2)) - sphereChartXAxis‖ < 1/4 := by
    apply hcont.eventually_lt_const
    simp [articleAnnulusHalfCenterFrame_symm_center hc hc1]
  filter_upwards [hnear] with w hn hw
  have hbase : ‖annulusPosition c (Real.artanh c) (θ+w.2)‖ = 1 := by
    have hsq : ‖annulusPosition c (Real.artanh c) (θ+w.2)‖^2 = 1 := by
      rw [annulusPosition_norm_sq c hc hc1,annulusRadius_boundary hc hc1,
        annulusHeight_boundary,Real.sq_sqrt (by nlinarith : 0 ≤ 1-c^2)]
      ring
    nlinarith [norm_nonneg (annulusPosition c (Real.artanh c) (θ+w.2))]
  have hstrict := annulusPosition_norm_strictMonoOn c hc hc1 (θ+w.2)
    (show Real.artanh c ∈ Ici (Real.artanh c) from Set.mem_Ici.mpr le_rfl)
    (show Real.artanh c+w.1 ∈ Ici (Real.artanh c) from Set.mem_Ici.mpr (by linarith))
    (show Real.artanh c < Real.artanh c+w.1 from by linarith)
  dsimp only at hstrict
  rw [hbase] at hstrict
  have hX := sphereChart_nearXAxis_add_ne_zero _ hn
  have hden : 0 < ‖(articleAnnulusHalfCenterFrame c θ 0).symm
      (annulusPosition c (Real.artanh c+w.1) (θ+w.2)) + sphereChartXAxis‖^2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hX)
  change 0 < (articleActualAnnulusChart c θ 0 (Real.artanh c+w.1) (θ+w.2)).ofLp 0
  rw [articleActualAnnulusChart_axis_eq]
  apply mul_pos (div_pos (by norm_num) hden)
  nlinarith


namespace BridgeScale


end BridgeScale

end SteklovLean.Realization.Finite


