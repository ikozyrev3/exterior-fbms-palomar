module

public import SteklovLean.Realization.Finite.BridgeHalfChartOperator
public import SteklovLean.Realization.Finite.PhysicalGraphTraceCorrection
public import SteklovLean.Realization.Finite.SphereChartGraphSecondForm

@[expose] public section

/-! The positive factor relating the half-chart graph equation to the
Euclidean mean-curvature trace of the actual stereographic image. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set
open scoped ContDiff RealInnerProductSpace
namespace SteklovLean.Realization.Finite

/-- The Euclidean mean-curvature trace of the actual image under the article
sphere chart, evaluated in the orthonormal frame obtained from the true graph
metric. The chart-coordinate unit normal and tangent frame are all included
in this definition. -/
def articleSphereChartGraphEuclideanTrace (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  let Y := horizontalEndGraphPoint f z
  let D := fderiv ℝ f z
  let d := sphereChartDenom Y
  let a := graphMetricNormalizingEquiv D 1
  let b := graphMetricNormalizingEquiv D Complex.I
  let n := heightGraphUnitNormal D
  inner ℝ (d • (fderiv ℝ sphereChart Y n))
      ((d^2) • (fderiv ℝ (fderiv ℝ (sphereChart ∘ horizontalEndGraphPoint f)) z a) a) +
    inner ℝ (d • (fderiv ℝ sphereChart Y n))
      ((d^2) • (fderiv ℝ (fderiv ℝ (sphereChart ∘ horizontalEndGraphPoint f)) z b) b)

/-- Exact chart factorization of the actual Euclidean graph curvature. In
the source notation the graph equation is `E₀(f) + P(f)`; the physical scalar
mean curvature is its product by the positive factor `d/|ñ|`. -/
theorem articleSphereChartGraphEuclideanTrace_eq
    {f : ℂ → ℝ} {s : Set ℂ} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    {z : ℂ} (hz : z ∈ s) (hY : ‖horizontalEndGraphPoint f z‖ < 1/4) :
    articleSphereChartGraphEuclideanTrace f z =
      sphereChartDenom (horizontalEndGraphPoint f z) /
        ‖heightGraphNormal (fderiv ℝ f z)‖ *
        (‖heightGraphNormal (fderiv ℝ f z)‖ * heightGraphMeanCurvatureTrace f z +
          articleBridgeHalfChartPotential z.re z.im (f z)
            (fderiv ℝ f z 1) (fderiv ℝ f z Complex.I)) := by
  let Y := horizontalEndGraphPoint f z
  let D := fderiv ℝ f z
  let d := sphereChartDenom Y
  let a := graphMetricNormalizingEquiv D 1
  let b := graphMetricNormalizingEquiv D Complex.I
  let n := heightGraphUnitNormal D
  have hdpos : 0 < d := by
    dsimp [d, Y]
    exact sphereChartDenom_pos_of_norm_lt_one _ (by linarith)
  have hd : d ≠ 0 := hdpos.ne'
  have hfd : DifferentiableAt ℝ f z :=
    ((hf.contDiffAt (hs.mem_nhds hz)).differentiableAt (by simp))
  have hgraph : ContDiffAt ℝ 2 (horizontalEndGraphPoint f) z := by
    apply (contDiffAt_piLp 2).2
    intro i
    fin_cases i
    · simpa [horizontalEndGraphPoint] using! Complex.reCLM.contDiff.contDiffAt
    · simpa [horizontalEndGraphPoint] using! Complex.imCLM.contDiff.contDiffAt
    · exact (hf.contDiffAt (hs.mem_nhds hz)).of_le (by norm_num)
  have hn : ∀ v, inner ℝ n (fderiv ℝ (horizontalEndGraphPoint f) z v) = 0 := by
    intro v
    exact heightGraphUnitNormal_orthogonal_actual_derivative hfd v
  have hgram := graphMetricNormalizingEquiv_orthonormal D
  have ha : inner ℝ (fderiv ℝ (horizontalEndGraphPoint f) z a)
      (fderiv ℝ (horizontalEndGraphPoint f) z a) = 1 := by
    rw [(horizontalEndGraphPoint_hasFDerivAt hfd).fderiv]
    simpa [a, D] using (orthonormal_iff_ite.mp hgram 0 0)
  have hb : inner ℝ (fderiv ℝ (horizontalEndGraphPoint f) z b)
      (fderiv ℝ (horizontalEndGraphPoint f) z b) = 1 := by
    rw [(horizontalEndGraphPoint_hasFDerivAt hfd).fderiv]
    simpa [b, D] using (orthonormal_iff_ite.mp hgram 1 1)
  have htrace := horizontalEndGraphPoint_normalized_trace hs hf hz
  have haxis (v : ℂ) :
      inner ℝ (fderiv ℝ sphereChart Y n)
        ((fderiv ℝ (fderiv ℝ (sphereChart ∘ horizontalEndGraphPoint f)) z v) v) =
        sphereChartEuclideanScale Y *
          (inner ℝ n ((fderiv ℝ (fderiv ℝ (horizontalEndGraphPoint f)) z v) v) -
            inner ℝ (fderiv ℝ (horizontalEndGraphPoint f) z v)
              (fderiv ℝ (horizontalEndGraphPoint f) z v) *
              inner ℝ (-(d)⁻¹ • (-sphereChartXAxis + (1/2 : ℝ) • Y)) n) := by
    simpa [Y, d] using
      (sphereChart_parametrization_second_normal hgraph (by linarith) n hn v v)
  have hscale : sphereChartEuclideanScale Y = d⁻¹ ^ 2 := by
    change (d ^ 2)⁻¹ = d⁻¹ ^ 2
    field_simp [hd]
  have hsum : articleSphereChartGraphEuclideanTrace f z =
      d * (heightGraphMeanCurvatureTrace f z - 2 *
        inner ℝ (-(d)⁻¹ • (-sphereChartXAxis + (1/2 : ℝ) • Y)) n) := by
    change inner ℝ (d • (fderiv ℝ sphereChart Y n))
        ((d^2) • (fderiv ℝ (fderiv ℝ (sphereChart ∘ horizontalEndGraphPoint f)) z a) a) +
      inner ℝ (d • (fderiv ℝ sphereChart Y n))
        ((d^2) • (fderiv ℝ (fderiv ℝ (sphereChart ∘ horizontalEndGraphPoint f)) z b) b) = _
    simp only [real_inner_smul_left, real_inner_smul_right]
    rw [haxis a, haxis b, hscale]
    have hC : inner ℝ (-(d)⁻¹ • (-sphereChartXAxis + (1/2 : ℝ) • Y)) n =
        -(d⁻¹) * inner ℝ (-sphereChartXAxis + (1/2 : ℝ) • Y) n := by
      rw [real_inner_smul_left]
    rw [hC]
    have hH : inner ℝ n ((fderiv ℝ (fderiv ℝ (horizontalEndGraphPoint f)) z a) a) +
        inner ℝ n ((fderiv ℝ (fderiv ℝ (horizontalEndGraphPoint f)) z b) b) =
        heightGraphMeanCurvatureTrace f z := by
      simpa only [a, b, n, D] using htrace
    rw [ha, hb]
    have hterm (u : ℝ) : d ^ 2 * (d * (d⁻¹ ^ 2 * u)) = d * u := by
      field_simp [hd]
    rw [hterm, hterm]
    linear_combination d * hH
  have hnformula : n =
      ‖heightGraphNormal D‖⁻¹ • heightGraphNormal D := by
    rfl
  have hV : inner ℝ (-sphereChartXAxis + (1/2 : ℝ) • Y) (heightGraphNormal D) =
      (1-z.re/2) * D 1 - z.im/2 * D Complex.I + f z/2 := by
    rw [inner_add_left, real_inner_smul_left]
    have haxis : inner ℝ sphereChartXAxis (heightGraphNormal D) = -D 1 := by
      simp [sphereChartXAxis, heightGraphNormal, EuclideanSpace.inner_single_left]
    have hneg : inner ℝ (-sphereChartXAxis) (heightGraphNormal D) = D 1 := by
      rw [inner_neg_left, haxis]
      ring
    have hy : inner ℝ Y (heightGraphNormal D) =
        -z.re * D 1 - z.im * D Complex.I + f z := by
      simp [Y, D, horizontalEndGraphPoint, heightGraphNormal,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]
      ring
    rw [hneg, hy]
    ring
  have hnorm : ‖Y‖ ^ 2 = z.re ^ 2 + z.im ^ 2 + (f z) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [Y, horizontalEndGraphPoint, Fin.sum_univ_succ]
    ring
  have hden : d = articleBridgeHalfChartDenominator z.re z.im (f z) := by
    change 1 - z.re + ‖Y‖ ^ 2 / 4 = _
    rw [hnorm]
    unfold articleBridgeHalfChartDenominator
    ring
  have hcorr0 : -2 * inner ℝ (-(d)⁻¹ • (-sphereChartXAxis + (1/2 : ℝ) • Y))
      (‖heightGraphNormal D‖⁻¹ • heightGraphNormal D) =
      2 * d⁻¹ * ‖heightGraphNormal D‖⁻¹ *
        ((1-z.re/2) * D 1 - z.im/2 * D Complex.I + f z/2) := by
    rw [real_inner_smul_left, real_inner_smul_right, hV]
    ring
  have hcorr : -2 * inner ℝ (-(d)⁻¹ • (-sphereChartXAxis + (1/2 : ℝ) • Y)) n =
      articleBridgeHalfChartPotential z.re z.im (f z) (D 1) (D Complex.I) /
        ‖heightGraphNormal D‖ := by
    rw [show n = ‖heightGraphNormal D‖⁻¹ • heightGraphNormal D by rfl,
      hcorr0, hden]
    rw [articleBridgeHalfChartPotential, articleBridgeHalfChartNumerator,
      articleBridgeHalfChartDenominator]
    field_simp [hd, norm_ne_zero_iff.mpr (heightGraphNormal_ne_zero D)]
    ring
  have hW : ‖heightGraphNormal D‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (heightGraphNormal_ne_zero D)
  calc
    articleSphereChartGraphEuclideanTrace f z =
        d * (heightGraphMeanCurvatureTrace f z -
          2 * inner ℝ (-(d)⁻¹ • (-sphereChartXAxis + (1/2 : ℝ) • Y)) n) := hsum
    _ = d * (heightGraphMeanCurvatureTrace f z +
          articleBridgeHalfChartPotential z.re z.im (f z) (D 1) (D Complex.I) /
            ‖heightGraphNormal D‖) := by
      congr 1
      linear_combination hcorr
    _ = sphereChartDenom (horizontalEndGraphPoint f z) /
        ‖heightGraphNormal (fderiv ℝ f z)‖ *
        (‖heightGraphNormal (fderiv ℝ f z)‖ * heightGraphMeanCurvatureTrace f z +
          articleBridgeHalfChartPotential z.re z.im (f z)
            (fderiv ℝ f z 1) (fderiv ℝ f z Complex.I)) := by
      dsimp [d, Y, D]
      have hW' : ‖heightGraphNormal (fderiv ℝ f z)‖ ≠ 0 := by simpa [D] using hW
      field_simp [hW']


end SteklovLean.Realization.Finite


