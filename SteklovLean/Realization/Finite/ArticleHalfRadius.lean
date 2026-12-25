module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import SteklovLean.Realization.Finite.ArticleHalfBridgeScale

@[expose] public section

/-! Near a half centre the horizontal chart radius of a point close to the tangent plane
is comparable to its distance to the centre, and is a regular function of the space. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Finite.BridgeScale

theorem chartPlane_radius_sq (W : ExteriorAmbient) :
    flatRadius (chartPlane W)^2 + (sphereChartInverse W).ofLp 2^2 = ‖sphereChartInverse W‖^2 := by
  have h : 0 ≤ articlePregluingRadiusSq (chartPlane W) := by
    unfold articlePregluingRadiusSq
    positivity
  unfold flatRadius
  rw [Real.sq_sqrt h,sphereChart_norm_sq_coords]
  rfl

theorem half_radius_comparison {W : ExteriorAmbient} (h : ‖W-sphereChartXAxis‖ ≤ 1/8)
    (hz : |W.ofLp 2| ≤ ‖W-sphereChartXAxis‖/2) :
    ‖W-sphereChartXAxis‖/2 ≤ flatRadius (chartPlane W) ∧
      flatRadius (chartPlane W) ≤ 2*‖W-sphereChartXAxis‖ ∧ ContDiffAt ℝ ∞ chartPlane W := by
  let D := ‖W-sphereChartXAxis‖
  let N := ‖W+sphereChartXAxis‖
  have hD : 0 ≤ D := norm_nonneg _
  change D ≤ 1/8 at h
  have two : ‖(2:ℝ) • sphereChartXAxis‖ = 2 := by
    rw [norm_smul]
    simp [sphereChartXAxis]
  have e1 : W+sphereChartXAxis = (2:ℝ) • sphereChartXAxis + (W-sphereChartXAxis) := by
    rw [two_smul]
    abel
  have n1 : 15/8 ≤ N := by
    have h1 := norm_sub_le_norm_add ((2:ℝ) • sphereChartXAxis) (W-sphereChartXAxis)
    rw [← e1,two] at h1
    change 2-D ≤ N at h1
    linarith
  have n2 : N ≤ 17/8 := by
    have h1 := norm_add_le ((2:ℝ) • sphereChartXAxis) (W-sphereChartXAxis)
    rw [← e1,two] at h1
    change N ≤ 2+D at h1
    linarith
  have hne : W+sphereChartXAxis ≠ 0 := norm_pos_iff.mp (by change 0 < N; linarith)
  have hN : 0 < N^2 := by positivity
  have m1 : (15/8)^2 ≤ N^2 := by gcongr
  have m2 : N^2 ≤ (17/8)^2 := by gcongr
  have r1 := chartPlane_radius_sq W
  rw [sphereChartInverse_norm_sq_distance W hne,sphereChartInverse_second_transverse_coord] at r1
  change _ + (2/N^2*(2*W.ofLp 2))^2 = 4*D^2/N^2 at r1
  have hz' : W.ofLp 2^2 ≤ D^2/4 := by
    have := sq_le_sq' (abs_le.mp hz).1 (abs_le.mp hz).2
    change _ ≤ (D/2)^2 at this
    linarith
  have r2 : flatRadius (chartPlane W)^2 = (4*D^2*N^2-16*W.ofLp 2^2)/(N^2)^2 := by
    rw [eq_div_iff (by positivity)]
    have h2 : 4*D^2/N^2*(N^2)^2 = 4*D^2*N^2 := by field_simp
    have h3 : (2/N^2*(2*W.ofLp 2))^2*(N^2)^2 = 16*W.ofLp 2^2 := by field_simp; ring
    linear_combination (N^2)^2*r1 + h2 - h3
  have hr : 0 ≤ flatRadius (chartPlane W) := Real.sqrt_nonneg _
  refine ⟨?_,?_,?_⟩
  · apply (sq_le_sq₀ (by positivity) hr).mp
    change (D/2)^2 ≤ _
    rw [r2,le_div_iff₀ (by positivity)]
    have h4 : (N^2)^2 ≤ (17/8)^2*N^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg D),mul_le_mul_of_nonneg_left m1 (sq_nonneg D)]
  · apply (sq_le_sq₀ hr (by positivity)).mp
    change _ ≤ (2*D)^2
    rw [r2,div_le_iff₀ (by positivity)]
    have h4 : (15/8)^2*N^2 ≤ (N^2)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg D),sq_nonneg (W.ofLp 2),
      mul_nonneg (sq_nonneg D) hN.le]
  · have h1 : ContDiff ℝ ∞ articlePregluingVerticalGraphProjection := by
      unfold articlePregluingVerticalGraphProjection
      fun_prop
    exact h1.contDiffAt.comp _ ((sphereChartInverse_contDiffAt_of_not_southPole _ hne).of_le le_top)

theorem flatRadius_contDiffAt {x : ℝ × ℝ} (h : 0 < flatRadius x) : ContDiffAt ℝ ∞ flatRadius x := by
  have h1 : ContDiffAt ℝ ∞ articlePregluingRadiusSq x := by
    unfold articlePregluingRadiusSq
    fun_prop
  exact h1.sqrt (Real.sqrt_pos.mp h).ne'

end SteklovLean.Realization.Finite.BridgeScale
