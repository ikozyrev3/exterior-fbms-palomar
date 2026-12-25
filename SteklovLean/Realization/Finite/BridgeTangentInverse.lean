module

public import SteklovLean.Realization.Finite.BridgeTangentHeight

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
open HigherCodimensionImmersionPullbackMetric

def horizontalAxis (i : Fin 2) := fderiv ℝ X x₀ (annulusCurvatureFrame c p i)

def tangentProjection (y : Model2) : ℝ × ℝ :=
  (inner ℝ (horizontalAxis c p 0) (X y - X x₀), inner ℝ (horizontalAxis c p 1) (X y - X x₀))

theorem tangentProjection_smooth : ContDiff ℝ ∞ (tangentProjection c p) :=
  ((innerSL ℝ (horizontalAxis c p 0)).contDiff.comp ((reading_smooth _).sub contDiff_const)).prodMk
    ((innerSL ℝ (horizontalAxis c p 1)).contDiff.comp ((reading_smooth _).sub contDiff_const))

include hc hc1 in
theorem axes (i j : Fin 2) :
    inner ℝ (horizontalAxis c p i) (horizontalAxis c p j) = if i=j then 1 else 0 := by
  have h := annulusCurvatureFrame_metric c hc hc1 p i j
  rw [pullbackInner_apply] at h
  change inner ℝ (show MazetMendesParametrization.Ambient from
    mfderiv (𝓡∂ 2) 𝓘(ℝ, MazetMendesParametrization.Ambient) (annulusCylinderPosition c) p
      (annulusCurvatureFrame c p i))
    (show MazetMendesParametrization.Ambient from
    mfderiv (𝓡∂ 2) 𝓘(ℝ, MazetMendesParametrization.Ambient) (annulusCylinderPosition c) p
      (annulusCurvatureFrame c p j)) = _ at h
  rw [annulusCylinderPosition_mfderiv hc hc1] at h
  exact h

include hc hc1 in
theorem projection_frame (j : Fin 2) :
    fderiv ℝ (tangentProjection c p) x₀ (annulusCurvatureFrame c p j) =
      (if 0=j then 1 else 0, if 1=j then 1 else 0) := by
  have h := ((reading_smooth (Real.arccos c)).differentiable (by simp) x₀).hasFDerivAt.sub_const (X x₀)
  have hd := ((innerSL ℝ (horizontalAxis c p 0)).hasFDerivAt.comp x₀ h).prodMk
    ((innerSL ℝ (horizontalAxis c p 1)).hasFDerivAt.comp x₀ h)
  exact (congrArg (fun L : Model2 →L[ℝ] ℝ × ℝ => L (annulusCurvatureFrame c p j))
    hd.fderiv).trans (Prod.ext (axes c hc hc1 p 0 j) (axes c hc hc1 p 1 j))

theorem tangent_inverse :
    ∃ g : ℝ × ℝ → Model2, ContDiffAt ℝ ∞ g 0 ∧ g 0 = x₀ ∧
      (∀ᶠ z in 𝓝 0, tangentProjection c p (g z) = z) ∧
      (∀ᶠ y in 𝓝 x₀, g (tangentProjection c p y) = y) ∧
      articleBridgeMiddleGraphTraceFreeCoefficient (fun u v => height c p (g (u,v))) =
        principal c hc hc1 p := by
  let f := tangentProjection c p
  let L := fderiv ℝ f x₀
  have hz : f x₀ = 0 := by simp [f,tangentProjection]
  have h0 : L (annulusCurvatureFrame c p 0) = (1,0) := by
    simpa [L,f] using projection_frame c hc hc1 p 0
  have h1 : L (annulusCurvatureFrame c p 1) = (0,1) := by
    simpa [L,f] using projection_frame c hc hc1 p 1
  have hs : Function.Surjective L.toLinearMap := by
    rintro ⟨u,v⟩
    refine ⟨u • annulusCurvatureFrame c p 0 + v • annulusCurvatureFrame c p 1,?_⟩
    change L _ = _
    rw [map_add,map_smul,map_smul,h0,h1]
    simp
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show Module.finrank ℝ Model2 = Module.finrank ℝ (ℝ × ℝ) by simp [Model2])).mpr hs
  let e := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs)
  have hf : ContDiffAt ℝ ∞ f x₀ := (tangentProjection_smooth c p).contDiffAt
  have hd : HasFDerivAt f (e : Model2 →L[ℝ] ℝ × ℝ) x₀ :=
    (hf.differentiableAt (by simp)).hasFDerivAt
  have ht := hf.hasStrictFDerivAt' hd (by simp)
  let g := ht.localInverse f e x₀
  have hg : ContDiffAt ℝ ∞ g (f x₀) := hf.to_localInverse hd (by simp)
  have hv : g (f x₀) = x₀ := ht.localInverse_apply_image
  have hr : ∀ᶠ z in 𝓝 (f x₀), f (g z) = z := ht.eventually_right_inverse
  have hD : fderiv ℝ g (f x₀) = (e.symm : (ℝ × ℝ) →L[ℝ] Model2) := ht.to_localInverse.hasFDerivAt.fderiv
  rw [hz] at hg hv hr hD
  refine ⟨g,hg,hv,hr,ht.eventually_left_inverse,height_coefficient c hc hc1 p g
    (hg.of_le (by simp)) hv ?_ ?_⟩
  · rw [hD]; exact e.symm_apply_eq.mpr h0.symm
  · rw [hD]; exact e.symm_apply_eq.mpr h1.symm

end SteklovLean.Realization.Finite.BridgeScale


