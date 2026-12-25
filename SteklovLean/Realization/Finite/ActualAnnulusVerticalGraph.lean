module

public import SteklovLean.Realization.Finite.ActualAnnulusChartDifferential
public import SteklovLean.Realization.Finite.ArticleVerticalGraphReparam

@[expose] public section

/-! The actual annulus as a local vertical graph. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- Vertical coordinates ordered as two horizontal coordinates and one height. -/
def articleAnnulusVerticalCoordinates (X : ExteriorAmbient) : (ℝ × ℝ) × ℝ :=
  ((X.ofLp 0, X.ofLp 1), X.ofLp 2)

theorem articleAnnulusVerticalCoordinates_contDiff :
    ContDiff ℝ ∞ articleAnnulusVerticalCoordinates := by
  unfold articleAnnulusVerticalCoordinates
  fun_prop

/-- The actual annulus in its marked chart, with the height as the last coordinate. -/
def articleAnnulusVerticalParam (c θ : ℝ) (q : ℝ × ℝ) : (ℝ × ℝ) × ℝ :=
  articleAnnulusVerticalCoordinates (articleActualAnnulusChart c θ 0 q.1 q.2)


theorem articleAnnulusVerticalParam_contDiffAt {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (θ : ℝ) : ContDiffAt ℝ ∞ (articleAnnulusVerticalParam c θ) (Real.artanh c, θ) :=
  articleAnnulusVerticalCoordinates_contDiff.contDiffAt.comp _
    (articleActualAnnulusChart_contDiffAt_center hc hc1 θ 0)


theorem articleAnnulusVerticalParam_horizontal_hasFDerivAt {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    HasFDerivAt (articleHorizontalProjection (articleAnnulusVerticalParam c θ))
      (c • ContinuousLinearMap.id ℝ (ℝ × ℝ)) (Real.artanh c, θ) := by
  let H := articleHorizontalProjection (articleAnnulusVerticalParam c θ)
  let A := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))
  have hH : DifferentiableAt ℝ H (Real.artanh c, θ) := by
    exact ((articleAnnulusVerticalParam_contDiffAt hc hc1 θ).fst).differentiableAt (by simp)
  have h₀ : HasDerivAt (fun t => H (t, θ)) (c, 0) (Real.artanh c) := by
    have h := A.hasFDerivAt.comp_hasDerivAt (Real.artanh c)
      (articleActualAnnulusChart_time_derivative_eq hc hc1 θ 0)
    simpa [H, A, articleHorizontalProjection, articleAnnulusVerticalParam,
      articleAnnulusVerticalCoordinates, Function.comp_def, sphereChartXAxis] using h
  have h₁ : HasDerivAt (fun φ => H (Real.artanh c, φ)) (0, c) θ := by
    have h := A.hasFDerivAt.comp_hasDerivAt θ
      (articleActualAnnulusChart_angle_derivative_zero_slope hc hc1 θ)
    simpa [H, A, articleHorizontalProjection, articleAnnulusVerticalParam,
      articleAnnulusVerticalCoordinates, Function.comp_def] using h
  have d₀ : HasDerivAt (fun t : ℝ => (t, θ)) (1, 0) (Real.artanh c) :=
    (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have d₁ : HasDerivAt (fun t : ℝ => (Real.artanh c, t)) (0, 1) θ :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have hd₀ : HasDerivAt (fun t => H (t, θ))
      (fderiv ℝ H (Real.artanh c, θ) (1, 0)) (Real.artanh c) :=
    by
      have hh : HasFDerivAt H (fderiv ℝ H (Real.artanh c, θ)) ((fun t : ℝ => (t, θ)) (Real.artanh c)) :=
        hH.hasFDerivAt
      simpa only [Function.comp_def] using hh.comp_hasDerivAt (Real.artanh c) d₀
  have hd₁ : HasDerivAt (fun t => H (Real.artanh c, t))
      (fderiv ℝ H (Real.artanh c, θ) (0, 1)) θ :=
    hH.hasFDerivAt.comp_hasDerivAt θ d₁
  have e₀ : fderiv ℝ H (Real.artanh c, θ) (1, 0) = (c, 0) :=
    hd₀.unique h₀
  have e₁ : fderiv ℝ H (Real.artanh c, θ) (0, 1) = (0, c) :=
    hd₁.unique h₁
  apply hH.hasFDerivAt.congr_fderiv
  apply ContinuousLinearMap.ext
  intro x
  have hx : x = x.1 • ((1, 0) : ℝ × ℝ) + x.2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  change fderiv ℝ H (Real.artanh c, θ) x = (c • ContinuousLinearMap.id ℝ (ℝ × ℝ)) x
  rw [hx, map_add, map_smul, map_smul, e₀, e₁]
  ext <;> simp <;> ring


end SteklovLean.Realization.Finite


