module

public import SteklovLean.HigherCodimensionImmersionSecondFundamentalFormSymmetry
public import SteklovLean.MazetMendesSecondFundamentalForm
public import SteklovLean.Realization.Finite.AnnulusImmersion

@[expose] public section

/-! Second fundamental form of the actual shifted article immersion.
The Hessian is derived from its literal chart reading, and diagonal
cancellation is proved after actual normal projection. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Bundle Manifold
open scoped ContDiff Manifold RealInnerProductSpace Topology
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)
open MazetMendesParametrization (Ambient)
open MazetMendesLocalThickening (reading)
open HigherCodimensionImmersionSecondFundamentalFormSymmetry
open HigherCodimensionImmersionGaussFormula HigherCodimensionImmersionGaussTensoriality
open HigherCodimensionImmersionPointwiseSecondFundamentalForm HigherCodimensionImmersionNormalProjection
local notation "Model2" => EuclideanSpace ℝ (Fin 2)

theorem annulus_immersionInChart_eq_reading (c : ℝ) (hc : 0 < c) (hc1 : c < 1) (p : HalfCylinder (Real.artanh c))
    (y : Model2) (hy : y ∈ Set.range (𝓡∂ 2)) :
    immersionInChart (annulusC2Immersion c hc hc1) p y = reading (Real.arccos c) y :=
  annulusCylinderPosition_ext_reading hc hc1 p y hy

/-- All within derivatives of the actual chart representative are the
ordinary derivatives of its proved smooth extension. -/
theorem annulus_fderivWithin_immersionInChart_eq (c : ℝ) (hc : 0 < c) (hc1 : c < 1) (p : HalfCylinder (Real.artanh c))
    (y : Model2) (hy : y ∈ Set.range (𝓡∂ 2)) :
    fderivWithin ℝ (immersionInChart (annulusC2Immersion c hc hc1) p)
      (Set.range (𝓡∂ 2)) y = fderiv ℝ (reading (Real.arccos c)) y := by
  rw [fderivWithin_congr' (fun z hz ↦ annulus_immersionInChart_eq_reading c hc hc1 p z hz) hy]
  exact fderivWithin_eq_fderiv ((𝓡∂ 2).uniqueDiffOn y hy)
    ((MazetMendesHalfCylinder.reading_smooth (Real.arccos c)).contDiffAt.differentiableAt (by simp))

/-- The derivative of the ambient pushforward of the canonical tangent
extension is the Hessian slice of the literal smooth reading. -/
theorem annulus_ambientPushforwardDifferential_eq_readingHessian (c : ℝ) (hc : 0 < c) (hc1 : c < 1) (p : HalfCylinder (Real.artanh c)) (v : Model2) :
    ambientPushforwardDifferential (annulusC2Immersion c hc hc1)
      (tangentExtension p v) p =
      fderivWithin ℝ (fun y : Model2 ↦ fderiv ℝ (reading (Real.arccos c)) y v)
        (Set.range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) p p) := by
  have h := ambientPushforwardDifferential_tangentExtension_eq_sndFDeriv
    (annulusC2Immersion c hc hc1) p (show TangentSpace (𝓡∂ 2) p from v)
  exact h.trans (fderivWithin_congr' (fun y hy ↦
    congrArg (fun L : Model2 →L[ℝ] Ambient ↦ L v)
      (annulus_fderivWithin_immersionInChart_eq c hc hc1 p y hy))
        (mem_range_self _))

/-- The actual pointwise second fundamental form is the normal projection
of the Hessian slice of the literal smooth position reading. -/
theorem annulus_pointwiseSecondFundamentalFormRaw_eq_readingHessian (c : ℝ) (hc : 0 < c) (hc1 : c < 1) (p : HalfCylinder (Real.artanh c)) (v w : Model2) :
    pointwiseSecondFundamentalFormRaw (annulusC2Immersion c hc hc1) p v w =
      normalComponent (annulusC2Immersion c hc hc1) p
        (fderivWithin ℝ (fun y : Model2 ↦ fderiv ℝ (reading (Real.arccos c)) y v)
          (Set.range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) p p) w) := by
  unfold pointwiseSecondFundamentalFormRaw secondFundamentalForm
  rw [annulus_ambientPushforwardDifferential_eq_readingHessian]
  rfl


theorem annulus_pointwiseSecondFundamentalFormRaw_time (c : ℝ) (hc : 0 < c) (hc1 : c < 1) (p : HalfCylinder (Real.artanh c)) :
    pointwiseSecondFundamentalFormRaw (annulusC2Immersion c hc hc1) p
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) =
      normalComponent (annulusC2Immersion c hc hc1) p
        ((MazetMendesSecondDerivatives.secondVector (Real.arccos c)
          (extChartAt (𝓡∂ 2) p p 0) (extChartAt (𝓡∂ 2) p p 1))) := by
  rw [annulus_pointwiseSecondFundamentalFormRaw_eq_readingHessian]
  have hx : extChartAt (𝓡∂ 2) p p ∈ Set.range (𝓡∂ 2) :=
    ⟨chartAt (EuclideanHalfSpace 2) p p,rfl⟩
  exact congrArg (normalComponent (annulusC2Immersion c hc hc1) p)
    (MazetMendesSecondFundamentalForm.readingHessian_time (Real.arccos c) (extChartAt (𝓡∂ 2) p p) hx)

/-- The angular diagonal of the actual pointwise second fundamental form. -/
theorem annulus_pointwiseSecondFundamentalFormRaw_angle (c : ℝ) (hc : 0 < c) (hc1 : c < 1) (p : HalfCylinder (Real.artanh c)) :
    pointwiseSecondFundamentalFormRaw (annulusC2Immersion c hc hc1) p
      (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) =
      normalComponent (annulusC2Immersion c hc hc1) p
        (-(MazetMendesSecondDerivatives.secondVector (Real.arccos c)
          (extChartAt (𝓡∂ 2) p p 0) (extChartAt (𝓡∂ 2) p p 1))) := by
  rw [annulus_pointwiseSecondFundamentalFormRaw_eq_readingHessian]
  have hx : extChartAt (𝓡∂ 2) p p ∈ Set.range (𝓡∂ 2) :=
    ⟨chartAt (EuclideanHalfSpace 2) p p,rfl⟩
  exact congrArg (normalComponent (annulusC2Immersion c hc hc1) p)
    (MazetMendesSecondFundamentalForm.readingHessian_angle (Real.arccos c) (extChartAt (𝓡∂ 2) p p) hx)


end SteklovLean.Realization.Finite


