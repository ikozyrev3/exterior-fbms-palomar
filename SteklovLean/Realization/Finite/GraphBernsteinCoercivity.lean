module

public import SteklovLean.Realization.Finite.GraphBernsteinWeight

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
namespace SteklovLean.Realization.Finite

/-- The actual inverse induced metric on horizontal covectors. -/
def graphDualMetricQuadratic (f : ℂ → ℝ) (z v : ℂ) : ℝ :=
  heightGraphPrincipalQuadratic (fderiv ℝ f z) v / heightGraphAreaDensity f z ^ 2

theorem graphDualMetricQuadratic_nonneg (f : ℂ → ℝ) (z v : ℂ) :
    0 ≤ graphDualMetricQuadratic f z v := by
  apply div_nonneg _ (sq_nonneg _)
  exact (by positivity : 0 ≤ v.re^2+v.im^2).trans
    (heightGraphPrincipalQuadratic_lower _ _)

theorem graphDualMetricQuadratic_upper (f : ℂ → ℝ) (z v : ℂ) :
    graphDualMetricQuadratic f z v ≤ ‖v‖^2 := by
  unfold graphDualMetricQuadratic
  apply (div_le_iff₀ (pow_pos (heightGraphAreaDensity_pos f z) 2)).2
  have h := heightGraphPrincipalQuadratic_upper (fderiv ℝ f z) v
  rw [heightGraphAreaDensity_sq]
  have hv : ‖v‖^2 = v.re^2+v.im^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hv]
  simpa only [mul_comm] using h

theorem graphDualMetricQuadratic_smul (f : ℂ → ℝ) (z v : ℂ) (t : ℝ) :
    graphDualMetricQuadratic f z (t • v) = t^2*graphDualMetricQuadratic f z v := by
  simp [graphDualMetricQuadratic, heightGraphPrincipalQuadratic]
  <;> ring

theorem graphDualMetricQuadratic_add_lower (f : ℂ → ℝ) (z v w : ℂ) :
    graphDualMetricQuadratic f z v / 2-graphDualMetricQuadratic f z w ≤
      graphDualMetricQuadratic f z (v+w) := by
  have h := graphDualMetricQuadratic_nonneg f z (v+(2:ℝ) • w)
  have he : graphDualMetricQuadratic f z (v+(2:ℝ) • w) =
      2*graphDualMetricQuadratic f z (v+w)-graphDualMetricQuadratic f z v+
        2*graphDualMetricQuadratic f z w := by
    simp [graphDualMetricQuadratic, heightGraphPrincipalQuadratic]
    <;> ring
  rw [he] at h
  linarith

theorem graphDualMetricQuadratic_height (f : ℂ → ℝ) (z : ℂ) :
    graphDualMetricQuadratic f z (graphHorizontalGradient f z) =
      1-(heightGraphAreaDensity f z ^ 2)⁻¹ := by
  have hn := ne_of_gt (heightGraphAreaDensity_pos f z)
  have hs := heightGraphAreaDensity_sq f z
  simp only [graphDualMetricQuadratic, heightGraphPrincipalQuadratic_eq,
    graphHorizontalGradient]
  field_simp
  nlinarith [hs]

theorem graphAreaMetricPair_eq_dual (f u : ℂ → ℝ) (z : ℂ) :
    graphAreaMetricPair f u u z = heightGraphAreaDensity f z *
      graphDualMetricQuadratic f z (graphHorizontalGradient u z) := by
  rw [graphAreaMetricPair_eq_linearized, heightGraphLinearizedBilinear_diag]
  unfold graphDualMetricQuadratic heightGraphLinearizedQuadratic
  have hn := ne_of_gt (heightGraphAreaDensity_pos f z)
  field_simp
  <;> ring

theorem graphDualMetricQuadratic_height_lower (f : ℂ → ℝ) (z : ℂ)
    (hW : 2 ≤ heightGraphAreaDensity f z) :
    3/4 ≤ graphDualMetricQuadratic f z (graphHorizontalGradient f z) := by
  rw [graphDualMetricQuadratic_height]
  have hs : 4 ≤ heightGraphAreaDensity f z ^ 2 := by nlinarith
  have hi : (heightGraphAreaDensity f z ^ 2)⁻¹ ≤ 1/4 := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4) hs
  linarith

theorem graphBernsteinPhase_gradient {f : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {z : ℂ} (hz : z ∈ s)
    (p : ℂ) (R H : ℝ) :
    graphHorizontalGradient (graphBernsteinPhase f p R H) z =
      (1/(2*H)) • graphHorizontalGradient f z+((-2/R^2 : ℝ)) • (z-p) := by
  apply Complex.ext
  · simp only [graphHorizontalGradient, Complex.add_re, Complex.smul_re]
    rw [graphBernsteinPhase_fderiv hs hf hz]
    simp [complex_real_inner_cartesian]
    <;> ring
  · simp only [graphHorizontalGradient, Complex.add_im, Complex.smul_im]
    rw [graphBernsteinPhase_fderiv hs hf hz]
    simp [complex_real_inner_cartesian]
    <;> ring

theorem graphBernsteinPhase_dual_lower {f : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {z : ℂ} (hz : z ∈ s)
    (p : ℂ) (R H : ℝ) (hW : 2 ≤ heightGraphAreaDensity f z) :
    (1/(2*H))^2*(3/4)/2-(-2/R^2)^2*‖z-p‖^2 ≤
      graphDualMetricQuadratic f z (graphHorizontalGradient (graphBernsteinPhase f p R H) z) := by
  rw [graphBernsteinPhase_gradient hs hf hz]
  have hl := graphDualMetricQuadratic_add_lower f z
    ((1/(2*H)) • graphHorizontalGradient f z) ((-2/R^2 : ℝ) • (z-p))
  rw [graphDualMetricQuadratic_smul, graphDualMetricQuadratic_smul] at hl
  have ha := mul_le_mul_of_nonneg_left (graphDualMetricQuadratic_height_lower f z hW)
    (sq_nonneg (1/(2*H)))
  have hb := mul_le_mul_of_nonneg_left (graphDualMetricQuadratic_upper f z (z-p))
    (sq_nonneg (-2/R^2))
  linarith

end SteklovLean.Realization.Finite


