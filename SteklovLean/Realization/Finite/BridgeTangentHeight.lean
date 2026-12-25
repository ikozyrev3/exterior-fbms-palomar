module

public import SteklovLean.Realization.Finite.ArticleBridgeEdgePositivity
public import SteklovLean.Realization.Finite.BridgePrincipal
public import SteklovLean.Realization.Finite.SourceGraphInteriorGeometry

@[expose] public section

noncomputable section
open Filter Set Manifold
open scoped Topology ContDiff Manifold
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open MazetMendesHalfCylinder MazetMendesLocalThickening
open HigherCodimensionImmersionPointwiseSecondFundamentalForm
open HigherCodimensionImmersionNormalProjection HigherCodimensionImmersionInducedMetric
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable (c : ℝ) (hc : 0 < c) (hc1 : c < 1) (p : HalfCylinder (Real.artanh c))
local notation "X" => reading (Real.arccos c)
local notation "x₀" => extChartAt (𝓡∂ 2) p p
local notation "n₀" => annulusGeometricNormal c p
local notation "A" => annulusC2Immersion c hc hc1

def height (y : Model2) : ℝ := inner ℝ n₀ (X y - X x₀)

theorem height_smooth : ContDiff ℝ ∞ (height c p) :=
  (innerSL ℝ n₀).contDiff.comp ((reading_smooth _).sub contDiff_const)

theorem height_deriv (y v : Model2) :
    fderiv ℝ (height c p) y v = inner ℝ n₀ (fderiv ℝ X y v) := by
  have h := (reading_smooth (Real.arccos c)).differentiable (by simp) y
  exact congrArg (fun L : Model2 →L[ℝ] ℝ => L v)
    ((innerSL ℝ n₀).hasFDerivAt.comp y (h.hasFDerivAt.sub_const (X x₀))).fderiv

include hc hc1 in
theorem height_flat : fderiv ℝ (height c p) x₀ = 0 := by
  ext v
  rw [height_deriv, real_inner_comm]
  apply (Submodule.mem_orthogonal _ _).mp (annulusGeometricNormal_mem c hc hc1 p)
  refine ⟨v, ?_⟩
  change mfderiv (𝓡∂ 2) 𝓘(ℝ, MazetMendesParametrization.Ambient)
    (annulusCylinderPosition c) p v = _
  rw [annulusCylinderPosition_mfderiv hc hc1]
  rfl

theorem height_hessian (v w : Model2) :
    fderiv ℝ (fderiv ℝ (height c p)) x₀ w v =
      inner ℝ n₀ (pointwiseSecondFundamentalFormRaw A p v w) := by
  have hs : ContDiffAt ℝ 2 X x₀ := (reading_smooth _).contDiffAt.of_le (by simp)
  have hd : DifferentiableAt ℝ (fun y => fderiv ℝ X y v) x₀ :=
    ((hs.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  rw [← secondDerivative_slice_eq_at ((height_smooth c p).contDiffAt.of_le (by simp)),
    annulus_pointwiseSecondFundamentalFormRaw_eq_readingHessian,
    fderivWithin_eq_fderiv ((𝓡∂ 2).uniqueDiffOn x₀ (mem_range_self _)) hd]
  have hproj (u : ExteriorAmbient) : inner ℝ n₀ (normalComponent A p u) = inner ℝ n₀ u := by
    unfold normalComponent
    rw [← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (annulusGeometricNormal_mem c hc hc1 p)]
  rw [hproj]
  simp_rw [height_deriv]
  exact congrArg (fun L : Model2 →L[ℝ] ℝ => L w)
    ((innerSL ℝ n₀).hasFDerivAt.comp x₀ hd.hasFDerivAt).fderiv

/-- Any smooth parametrization whose derivative is the induced orthonormal
frame yields the same quadratic coefficient in the vertical graph. -/
theorem height_coefficient (g : ℝ × ℝ → Model2)
    (hg : ContDiffAt ℝ 2 g 0) (h0 : g 0 = x₀)
    (h1 : fderiv ℝ g 0 (1,0) = annulusCurvatureFrame c p 0)
    (h2 : fderiv ℝ g 0 (0,1) = annulusCurvatureFrame c p 1) :
    articleBridgeMiddleGraphTraceFreeCoefficient (fun u v => height c p (g (u,v))) =
      principal c hc hc1 p := by
  have hh : ContDiffAt ℝ 2 (height c p) (g 0) :=
    (height_smooth c p).contDiffAt.of_le (by simp)
  have he (v : ℝ × ℝ) :
      articleBridgeMiddleGraphHessian (fun u v => height c p (g (u,v))) v v =
        inner ℝ n₀ (pointwiseSecondFundamentalFormRaw A p (fderiv ℝ g 0 v) (fderiv ℝ g 0 v)) := by
    change fderiv ℝ (fderiv ℝ (height c p ∘ g)) 0 v v = _
    rw [← secondDerivative_slice_eq_at (hh.comp _ hg), secondDerivative_comp_at hh hg,
      h0, height_flat c hc hc1 p, zero_apply, zero_add,
      height_hessian c hc hc1 p]
  unfold articleBridgeMiddleGraphTraceFreeCoefficient principal
  rw [he, he, h1, h2]
  dsimp only
  rw [inner_sub_right]

end SteklovLean.Realization.Finite.BridgeScale


