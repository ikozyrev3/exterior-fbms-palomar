module

public import SteklovLean.Realization.Analytic.ArticleGraphPolarCurrentDivergence
public import SteklovLean.Realization.Analytic.ArticleSphereConformalGraphCurrent
public import SteklovLean.Realization.Analytic.NeckCoordinateTensorFields

@[expose] public section

/-! Polar divergence for the actual Xi-chart graph current. -/

noncomputable section
namespace Steklov.Realization.Analytic
open SteklovLean.CatenoidHarmonicEndData (dot3)
set_option maxHeartbeats 1000000

def articleSphereGraphChartCurrentX
    (a₀ a₁ a₂ : ℝ) (f : ArticleSphereGraphDomain → ℝ)
    (z : ArticleSphereGraphDomain) : ℝ :=
  (articleSphereConformalGraphCurrent
    (articleSphereGraphChartDensity f)
    (articleSphereGraphChartSlopeX f) (articleSphereGraphChartSlopeY f)
    (articleSphereGraphChartAxisRotationX a₀ a₁ a₂ f)
    (articleSphereGraphChartAxisRotationY a₀ a₁ a₂ f)
    (articleSphereGraphChartAxisRotationZ a₀ a₁ a₂ f)
    (articleSphereGraphChartAreaWeight f) z).1

def articleSphereGraphChartCurrentY
    (a₀ a₁ a₂ : ℝ) (f : ArticleSphereGraphDomain → ℝ)
    (z : ArticleSphereGraphDomain) : ℝ :=
  (articleSphereConformalGraphCurrent
    (articleSphereGraphChartDensity f)
    (articleSphereGraphChartSlopeX f) (articleSphereGraphChartSlopeY f)
    (articleSphereGraphChartAxisRotationX a₀ a₁ a₂ f)
    (articleSphereGraphChartAxisRotationY a₀ a₁ a₂ f)
    (articleSphereGraphChartAxisRotationZ a₀ a₁ a₂ f)
    (articleSphereGraphChartAreaWeight f) z).2

def articleSphereGraphChartPolarRadialCurrent
    (a₀ a₁ a₂ : ℝ) (f : ArticleSphereGraphDomain → ℝ)
    (r θ : ℝ) : ℝ :=
  planarCurrentPolarRadial
    (articleSphereGraphChartCurrentX a₀ a₁ a₂ f)
    (articleSphereGraphChartCurrentY a₀ a₁ a₂ f) r θ

def articleSphereGraphChartPolarAngularCurrent'
    (a₀ a₁ a₂ : ℝ) (f : ArticleSphereGraphDomain → ℝ)
    (r θ : ℝ) : ℝ :=
  planarCurrentPolarAngular
    (articleSphereGraphChartCurrentX a₀ a₁ a₂ f)
    (articleSphereGraphChartCurrentY a₀ a₁ a₂ f) r θ

/-- On the regular Xi chart, a C² height graph gives a C¹ actual first
component of the conformally weighted graph current. -/
theorem articleSphereGraphChartCurrentX_contDiffAt_of_c2
    (a₀ a₁ a₂ : ℝ) (f : ArticleSphereGraphDomain → ℝ)
    (p : ArticleSphereGraphDomain)
    (hf : ContDiffAt ℝ 2 f p)
    (hD : articleSphereDenominatorCoord p.1 p.2 (f p) ≠ 0) :
    ContDiffAt ℝ 1 (articleSphereGraphChartCurrentX a₀ a₁ a₂ f) p := by
  have hp1 : ContDiffAt ℝ 1 (fderiv ℝ f) p :=
    hf.fderiv_right (m := 1) (by norm_num)
  have hpx : ContDiffAt ℝ 1 (flatGraphHeightPx f) p := by
    change ContDiffAt ℝ 1
      (fun z => (fderiv ℝ f z) flatGraphCoordinateX) p
    exact hp1.clm_apply contDiffAt_const
  have hpy : ContDiffAt ℝ 1 (flatGraphHeightPy f) p := by
    change ContDiffAt ℝ 1
      (fun z => (fderiv ℝ f z) flatGraphCoordinateY) p
    exact hp1.clm_apply contDiffAt_const
  have hpxD : DifferentiableAt ℝ (flatGraphHeightPx f) p := by
    change DifferentiableAt ℝ
      (fun z => (fderiv ℝ f z) flatGraphCoordinateX) p
    exact (hp1.clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hpyD : DifferentiableAt ℝ (flatGraphHeightPy f) p := by
    change DifferentiableAt ℝ
      (fun z => (fderiv ℝ f z) flatGraphCoordinateY) p
    exact (hp1.clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hf1 : ContDiffAt ℝ 1 f p := hf.of_le (by norm_num)
  have hden : ContDiffAt ℝ 1
      (fun z => articleSphereDenominatorCoord z.1 z.2 (f z)) p := by
    unfold articleSphereDenominatorCoord
    fun_prop
  have hrho : ContDiffAt ℝ 1 (articleSphereGraphChartDensity f) p := by
    unfold articleSphereGraphChartDensity articleSphereConformalDensityCoord
    exact (hden.inv hD).pow 2
  have hVx : ContDiffAt ℝ 1 (articleSphereGraphChartAxisRotationX a₀ a₁ a₂ f) p := by
    unfold articleSphereGraphChartAxisRotationX articleSphereGraphChartAxisRotation
      articleSphereAxisRotationPullbackCoord
    fun_prop
  have hVy : ContDiffAt ℝ 1 (articleSphereGraphChartAxisRotationY a₀ a₁ a₂ f) p := by
    unfold articleSphereGraphChartAxisRotationY articleSphereGraphChartAxisRotation
      articleSphereAxisRotationPullbackCoord
    fun_prop
  have hVz : ContDiffAt ℝ 1 (articleSphereGraphChartAxisRotationZ a₀ a₁ a₂ f) p := by
    unfold articleSphereGraphChartAxisRotationZ articleSphereGraphChartAxisRotation
      articleSphereAxisRotationPullbackCoord
    fun_prop
  have hW : ContDiffAt ℝ 1 (articleSphereGraphChartAreaWeight f) p := by
    unfold articleSphereGraphChartAreaWeight flatGraphKillingHeightW flatGraphW
    fun_prop (disch := positivity)
  have hWpos : 0 < articleSphereGraphChartAreaWeight f p := by
    exact flatGraphW_pos (flatGraphHeightPx f p, flatGraphHeightPy f p)
  have hW0 : articleSphereGraphChartAreaWeight f p ≠ 0 := ne_of_gt hWpos
  have hpxChart : ContDiffAt ℝ 1 (articleSphereGraphChartSlopeX f) p := by
    simpa [articleSphereGraphChartSlopeX] using hpx
  have hpyChart : ContDiffAt ℝ 1 (articleSphereGraphChartSlopeY f) p := by
    simpa [articleSphereGraphChartSlopeY] using hpy
  unfold articleSphereGraphChartCurrentX articleSphereConformalGraphCurrent
  fun_prop (disch := positivity) [flatGraphKillingQ]

/-- On the regular Xi chart, a C² height graph gives a C¹ actual second
component of the conformally weighted graph current. -/
theorem articleSphereGraphChartCurrentY_contDiffAt_of_c2
    (a₀ a₁ a₂ : ℝ) (f : ArticleSphereGraphDomain → ℝ)
    (p : ArticleSphereGraphDomain)
    (hf : ContDiffAt ℝ 2 f p)
    (hD : articleSphereDenominatorCoord p.1 p.2 (f p) ≠ 0) :
    ContDiffAt ℝ 1 (articleSphereGraphChartCurrentY a₀ a₁ a₂ f) p := by
  have hp1 : ContDiffAt ℝ 1 (fderiv ℝ f) p :=
    hf.fderiv_right (m := 1) (by norm_num)
  have hpx : ContDiffAt ℝ 1 (flatGraphHeightPx f) p := by
    change ContDiffAt ℝ 1
      (fun z => (fderiv ℝ f z) flatGraphCoordinateX) p
    exact hp1.clm_apply contDiffAt_const
  have hpy : ContDiffAt ℝ 1 (flatGraphHeightPy f) p := by
    change ContDiffAt ℝ 1
      (fun z => (fderiv ℝ f z) flatGraphCoordinateY) p
    exact hp1.clm_apply contDiffAt_const
  have hpxD : DifferentiableAt ℝ (flatGraphHeightPx f) p := by
    change DifferentiableAt ℝ
      (fun z => (fderiv ℝ f z) flatGraphCoordinateX) p
    exact (hp1.clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hpyD : DifferentiableAt ℝ (flatGraphHeightPy f) p := by
    change DifferentiableAt ℝ
      (fun z => (fderiv ℝ f z) flatGraphCoordinateY) p
    exact (hp1.clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hf1 : ContDiffAt ℝ 1 f p := hf.of_le (by norm_num)
  have hden : ContDiffAt ℝ 1
      (fun z => articleSphereDenominatorCoord z.1 z.2 (f z)) p := by
    unfold articleSphereDenominatorCoord
    fun_prop
  have hrho : ContDiffAt ℝ 1 (articleSphereGraphChartDensity f) p := by
    unfold articleSphereGraphChartDensity articleSphereConformalDensityCoord
    exact (hden.inv hD).pow 2
  have hVx : ContDiffAt ℝ 1 (articleSphereGraphChartAxisRotationX a₀ a₁ a₂ f) p := by
    unfold articleSphereGraphChartAxisRotationX articleSphereGraphChartAxisRotation
      articleSphereAxisRotationPullbackCoord
    fun_prop
  have hVy : ContDiffAt ℝ 1 (articleSphereGraphChartAxisRotationY a₀ a₁ a₂ f) p := by
    unfold articleSphereGraphChartAxisRotationY articleSphereGraphChartAxisRotation
      articleSphereAxisRotationPullbackCoord
    fun_prop
  have hVz : ContDiffAt ℝ 1 (articleSphereGraphChartAxisRotationZ a₀ a₁ a₂ f) p := by
    unfold articleSphereGraphChartAxisRotationZ articleSphereGraphChartAxisRotation
      articleSphereAxisRotationPullbackCoord
    fun_prop
  have hW : ContDiffAt ℝ 1 (articleSphereGraphChartAreaWeight f) p := by
    unfold articleSphereGraphChartAreaWeight flatGraphKillingHeightW flatGraphW
    fun_prop (disch := positivity)
  have hWpos : 0 < articleSphereGraphChartAreaWeight f p := by
    exact flatGraphW_pos (flatGraphHeightPx f p, flatGraphHeightPy f p)
  have hW0 : articleSphereGraphChartAreaWeight f p ≠ 0 := ne_of_gt hWpos
  have hpxChart : ContDiffAt ℝ 1 (articleSphereGraphChartSlopeX f) p := by
    simpa [articleSphereGraphChartSlopeX] using hpx
  have hpyChart : ContDiffAt ℝ 1 (articleSphereGraphChartSlopeY f) p := by
    simpa [articleSphereGraphChartSlopeY] using hpy
  unfold articleSphereGraphChartCurrentY articleSphereConformalGraphCurrent
  fun_prop (disch := positivity) [flatGraphKillingQ]

/-- The radial current along a polar ray is differentiable whenever the
underlying graph is C² at that point in the regular Xi chart. -/
theorem articleSphereGraphChartPolarRadialCurrent_differentiableAt
    (a₀ a₁ a₂ : ℝ) (f : ArticleSphereGraphDomain → ℝ)
    (r θ : ℝ)
    (hf : ContDiffAt ℝ 2 f (realPolarPoint r θ))
    (hD : articleSphereDenominatorCoord
      (realPolarPoint r θ).1 (realPolarPoint r θ).2
      (f (realPolarPoint r θ)) ≠ 0) :
    DifferentiableAt ℝ
      (fun s => articleSphereGraphChartPolarRadialCurrent a₀ a₁ a₂ f s θ) r := by
  have hJx := articleSphereGraphChartCurrentX_contDiffAt_of_c2
    a₀ a₁ a₂ f (realPolarPoint r θ) hf hD
  have hJy := articleSphereGraphChartCurrentY_contDiffAt_of_c2
    a₀ a₁ a₂ f (realPolarPoint r θ) hf hD
  have hcurve : DifferentiableAt ℝ (fun s => realPolarPoint s θ) r :=
    (realPolarPoint_radial_hasDerivAt r θ).differentiableAt
  change DifferentiableAt ℝ
    (fun s => Real.cos θ *
      articleSphereGraphChartCurrentX a₀ a₁ a₂ f (realPolarPoint s θ) +
      Real.sin θ * articleSphereGraphChartCurrentY a₀ a₁ a₂ f
        (realPolarPoint s θ)) r
  fun_prop

/-- The angular current along a circle is differentiable whenever the
underlying graph is C² at the corresponding regular Xi-chart point. -/
theorem articleSphereGraphChartPolarAngularCurrent_differentiableAt
    (a₀ a₁ a₂ : ℝ) (f : ArticleSphereGraphDomain → ℝ)
    (r θ : ℝ)
    (hf : ContDiffAt ℝ 2 f (realPolarPoint r θ))
    (hD : articleSphereDenominatorCoord
      (realPolarPoint r θ).1 (realPolarPoint r θ).2
      (f (realPolarPoint r θ)) ≠ 0) :
    DifferentiableAt ℝ
      (fun φ => articleSphereGraphChartPolarAngularCurrent' a₀ a₁ a₂ f r φ) θ := by
  have hJx := articleSphereGraphChartCurrentX_contDiffAt_of_c2
    a₀ a₁ a₂ f (realPolarPoint r θ) hf hD
  have hJy := articleSphereGraphChartCurrentY_contDiffAt_of_c2
    a₀ a₁ a₂ f (realPolarPoint r θ) hf hD
  have hcurve : DifferentiableAt ℝ (fun φ => realPolarPoint r φ) θ :=
    (realPolarPoint_angular_hasDerivAt r θ).differentiableAt
  change DifferentiableAt ℝ
    (fun φ => -Real.sin φ *
      articleSphereGraphChartCurrentX a₀ a₁ a₂ f (realPolarPoint r φ) +
      Real.cos φ * articleSphereGraphChartCurrentY a₀ a₁ a₂ f
        (realPolarPoint r φ)) θ
  fun_prop

/-- On a regular Xi chart, the actual graph-current polar fields satisfy the
weighted polar divergence identity, with the right-hand side equal to the
exact conformal mean-curvature source of the C² graph. -/
theorem articleSphereGraphChartPolarCurrent_weightedDivergence_eq_source
    (a₀ a₁ a₂ : ℝ) (f : ArticleSphereGraphDomain → ℝ)
    (r θ : ℝ)
    (hf : ContDiffAt ℝ 2 f (realPolarPoint r θ))
    (hD : articleSphereDenominatorCoord
      (realPolarPoint r θ).1 (realPolarPoint r θ).2
      (f (realPolarPoint r θ)) ≠ 0) :
    deriv (fun s => s * articleSphereGraphChartPolarRadialCurrent
      a₀ a₁ a₂ f s θ) r +
      deriv (fun φ => articleSphereGraphChartPolarAngularCurrent'
        a₀ a₁ a₂ f r φ) θ =
      r * (articleSphereGraphChartDensity f (realPolarPoint r θ) *
        articleSphereGraphChartAreaWeight f (realPolarPoint r θ) *
          articleSphereGraphChartConformalMeanCurvatureFactor f
            (realPolarPoint r θ).1 (realPolarPoint r θ).2 *
        dot3 (articleSphereGraphChartAxisRotation a₀ a₁ a₂ f
          (realPolarPoint r θ))
          (flatGraphUnitNormalWithWeight
            (articleSphereGraphChartSlopeX f (realPolarPoint r θ))
            (articleSphereGraphChartSlopeY f (realPolarPoint r θ))
            (articleSphereGraphChartAreaWeight f (realPolarPoint r θ)))) := by
  let p := realPolarPoint r θ
  let Jx := articleSphereGraphChartCurrentX a₀ a₁ a₂ f
  let Jy := articleSphereGraphChartCurrentY a₀ a₁ a₂ f
  have hJx : DifferentiableAt ℝ Jx p := by
    exact (articleSphereGraphChartCurrentX_contDiffAt_of_c2
      a₀ a₁ a₂ f p hf hD).differentiableAt (by norm_num)
  have hJy : DifferentiableAt ℝ Jy p := by
    exact (articleSphereGraphChartCurrentY_contDiffAt_of_c2
      a₀ a₁ a₂ f p hf hD).differentiableAt (by norm_num)
  have hpolar := planarCurrentPolarWeightedDivergence_eq Jx Jy r θ hJx hJy
  have hlineX : HasDerivAt (fun t : ℝ => (t, p.2)) (1, 0) p.1 := by
    simpa using (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hlineY : HasDerivAt (fun t : ℝ => (p.1, t)) (0, 1) p.2 := by
    simpa using (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have hcoordX : fderiv ℝ Jx p (1, 0) =
      deriv (fun t => Jx (t, p.2)) p.1 := by
    exact (hJx.hasFDerivAt.comp_hasDerivAt p.1 hlineX).deriv.symm
  have hcoordY : fderiv ℝ Jy p (0, 1) =
      deriv (fun t => Jy (p.1, t)) p.2 := by
    exact (hJy.hasFDerivAt.comp_hasDerivAt p.2 hlineY).deriv.symm
  have hsource := articleSphereGraphChartCurrent_divergence_eq_source_of_c2
    a₀ a₁ a₂ f p.1 p.2 hf hD
  calc
    _ = r * (fderiv ℝ Jx p (1, 0) + fderiv ℝ Jy p (0, 1)) := by
      simpa [p, Jx, Jy, articleSphereGraphChartPolarRadialCurrent,
        articleSphereGraphChartPolarAngularCurrent', planarCurrentPolarRadial,
        planarCurrentPolarAngular] using hpolar
    _ = r * (deriv (fun t => Jx (t, p.2)) p.1 +
          deriv (fun t => Jy (p.1, t)) p.2) := by rw [hcoordX, hcoordY]
    _ = _ := by
      apply congrArg (fun q : ℝ => r * q)
      simpa [p, Jx, Jy, articleSphereGraphChartCurrentX,
        articleSphereGraphChartCurrentY,
        articleSphereGraphChartConformalMeanCurvatureFactor,
        articleSphereGraphChartSlopeX, articleSphereGraphChartSlopeY] using hsource

end Steklov.Realization.Analytic


