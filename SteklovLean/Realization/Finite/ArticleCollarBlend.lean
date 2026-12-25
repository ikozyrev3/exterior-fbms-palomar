module

public import SteklovLean.Realization.Finite.ArticleCollarAttachment

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Interpolate using only the actual domain of the recovered outer graph. -/
noncomputable section
open scoped ContDiff
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open ForceBallField
private abbrev Plane := ℝ × ℝ
variable {c τ d r : ℝ} {U V : Type} [Fintype U] [Fintype V]
variable {A : FiniteDoublingData c U V}

theorem halfCollar_outer {ρ : ℝ} (hr : 0 < ρ) {x : Plane} (hx : x ∈ halfCollar ρ)
    (hu : (3*ρ)^2 ≤ articlePregluingRadiusSq x) : x ∈ halfAnnulus ρ := by
  have he : physicalRadiusFlatDisplacement x ^ 2 = articlePregluingRadiusSq x :=
    physicalRadiusFlatDisplacement_sq x
  have hp := physicalRadiusFlatDisplacement_nonneg x
  exact ⟨hx.1,(sq_le_sq₀ (by positivity) hp).mp (hu.trans_eq he.symm),
    (sq_le_sq₀ hp (by positivity)).mp (he.trans_le hx.2.2)⟩

theorem blend_continuous {ρ : ℝ} (hr : 0 < ρ) {plateau outer : Plane → ℝ}
    (hp : ContinuousOn plateau (halfCollar ρ)) (ho : ContinuousOn outer (halfAnnulus ρ)) :
    ContinuousOn (articlePregluingOuterInterpolation ρ plateau outer) (halfCollar ρ) := by
  let S := halfCollar ρ
  let L := S ∩ {x | articlePregluingRadiusSq x ≤ (3*ρ)^2}
  let R := S ∩ {x | (3*ρ)^2 ≤ articlePregluingRadiusSq x}
  let F := articlePregluingOuterInterpolation ρ plateau outer
  have hs := (halfCollar_compact ρ).isClosed
  have hsq : Continuous articlePregluingRadiusSq := by unfold articlePregluingRadiusSq; fun_prop
  have hl : ContinuousOn F L := (hp.mono inter_subset_left).congr
    (fun x hx => articlePregluingOuterInterpolation_eq_plateau hr plateau outer x hx.2)
  have hw : ContinuousOn (articlePregluingRadialWeight (3*ρ) (4*ρ)) R :=
    articlePregluingRadialWeight_contDiff.continuous.continuousOn
  have hu : ContinuousOn F R := (hw.mul (hp.mono inter_subset_left)).add
    ((continuousOn_const.sub hw).mul (ho.mono (fun _ hx => halfCollar_outer hr hx.1 hx.2)))
  exact (hl.union_of_isClosed hu (hs.inter (isClosed_le hsq continuous_const))
    (hs.inter (isClosed_le continuous_const hsq))).mono (fun x hx =>
      (le_total (articlePregluingRadiusSq x) ((3*ρ)^2)).imp (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩))

theorem collar_interpolant_embedding {ρ : ℝ} (hr : 0 < ρ) (hs : 4*ρ < 1)
    {tail plateau outer : Plane → ℝ} (ht : ContinuousOn tail (halfCollar ρ))
    (hp : ContinuousOn plateau (halfCollar ρ)) (ho : ContinuousOn outer (halfAnnulus ρ)) :
    IsClosedEmbedding (collarMap ρ (articlePregluingThreeStageInterpolation ρ tail plateau outer)) := by
  have hw : ContinuousOn (articlePregluingRadialWeight ρ (2*ρ)) (halfCollar ρ) :=
    articlePregluingRadialWeight_contDiff.continuous.continuousOn
  exact collarMap_embedding hr hs ((hw.mul ht).add
    ((continuousOn_const.sub hw).mul (blend_continuous hr hp ho)))

theorem collarAtlas.interpolant_embedding (h : collarAtlas A τ d r) (ht : 0 < τ)
    (hsmall : 4*Real.sqrt τ < 1) (j : V)
    (hout : ∀ i, ContinuousOn (h.height i j) (halfAnnulus (Real.sqrt τ)))
    {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {a k b : ℝ} (ha : 0 < a) (hk : a*(14+3*|k|/4) ≤ 1/4)
    (hb : |b| ≤ 1/24) (hr : a*(Real.cosh 1 + 1) ≤ Real.sqrt τ)
    (B : ℝ → ℝ → ℝ) (hB : Continuous (Function.uncurry B))
    (gap : Plane → ℝ) (hg : ContinuousOn gap (halfCollar (Real.sqrt τ)))
    (s : ℝ) (hsg : |s| = 1) :
    IsClosedEmbedding (collarMap (Real.sqrt τ)
      (interpolant χ a k b (Real.sqrt τ) B gap (h.outerData j) s)) := by
  exact collar_interpolant_embedding (Real.sqrt_pos.mpr ht) hsmall
    (tailHeight_continuous hc he hs hn hm ha hk hb hr hsg B hB)
    (show ContinuousOn (articlePregluingPlateauGraph s (Function.uncurry B) gap)
      (halfCollar (Real.sqrt τ)) from hB.continuousOn.add (continuousOn_const.mul hg))
    (hout (if s < 0 then 0 else 1))

open ScaledHolder


end SteklovLean.Realization.Finite.BridgeScale
