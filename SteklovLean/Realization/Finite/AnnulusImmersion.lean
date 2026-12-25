module

public import SteklovLean.MazetMendesLocalThickening
public import SteklovLean.Realization.Finite.AnnulusSmooth

@[expose] public section

/-! A derived C2 immersion of the literal article map on its shifted carrier.
The native normal thickening is reused with the exact standard chart reading.
No immersion or ambient chart hypothesis is supplied by the caller. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Manifold
open scoped ContDiff Manifold
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)
open FraserSargentHalfCylinderCharts (boundaryChart exists_boundaryChart)
open MazetMendesParametrization (Ambient)
open MazetMendesLocalThickening
local notation "Model2" => EuclideanSpace ℝ (Fin 2)

theorem annulusCylinderPosition_isImmersionAtOfComplement {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (q : HalfCylinder (Real.artanh c)) :
    Manifold.IsImmersionAtOfComplement
      (Normal (Real.arccos c) (extChartAt (𝓡∂ 2) q q))
      (𝓡∂ 2) 𝓘(ℝ, Ambient) 2 (annulusCylinderPosition c) q := by
  let α := Real.arccos c
  have hα : 0 ≤ α := Real.arccos_nonneg c
  have hα1 : α < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hc
  let a := (exists_boundaryChart (Real.artanh c) q).choose
  let d := boundaryChart (Real.artanh c) a
  have hqd : q ∈ d.source := (exists_boundaryChart (Real.artanh c) q).choose_spec
  let x : Model2 := (d q).1
  have hx : 0 ≤ x 0 := (d q).property
  obtain ⟨C, hxc, hC, hceq⟩ := exists_compatible_ambientChart α x hα hα1 hx
  have hreadq : reading α x = annulusCylinderPosition c q := by
    have h := annulusCylinderPosition_chart hc hc1 a (d q)
    change annulusCylinderPosition c (d.symm (d q)) = reading α x at h
    rw [d.left_inv hqd] at h
    exact h.symm
  let V : Set (EuclideanHalfSpace 2) :=
    (fun p : EuclideanHalfSpace 2 ↦ (p.1, (0 : Normal α x))) ⁻¹'
      (localThickening α x hα hα1 hx).source
  have hV : IsOpen V :=
    (localThickening α x hα hα1 hx).open_source.preimage
      (continuous_subtype_val.prodMk continuous_const)
  let U : Set (HalfCylinder (Real.artanh c)) := d.source ∩ d ⁻¹' V
  have hU : IsOpen U := d.isOpen_inter_preimage hV
  have hqU : q ∈ U := ⟨hqd, mem_localThickening_source α x hα hα1 hx⟩
  let D := d.restr U
  have hqD : q ∈ D.source := by
    rw [d.restr_source' U hU]
    exact ⟨hqd, hqU⟩
  have hD : D ∈ IsManifold.maximalAtlas (𝓡∂ 2) 2 (HalfCylinder (Real.artanh c)) := by
    have hd : d ∈ atlas (EuclideanHalfSpace 2) (HalfCylinder (Real.artanh c)) := ⟨a,rfl⟩
    have hdmax := IsManifold.subset_maximalAtlas (I := 𝓡∂ 2) (n := 2) hd
    exact restr_mem_maximalAtlas (contDiffGroupoid 2 (𝓡∂ 2)) hdmax hU
  apply Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
    (annulusCylinderPosition_continuous hc hc1).continuousAt
    (splitting α x hα hα1 hx) D C hqD (hreadq ▸ hxc) hD hC
  intro y hy
  have hyrange : y ∈ Set.range (𝓡∂ 2) := D.extend_target_subset_range hy
  have hinv : ((𝓡∂ 2).symm y).1 = y := (𝓡∂ 2).right_inv hyrange
  have hsource := (D.extend (𝓡∂ 2)).map_target hy
  have hdsource : d.symm ((𝓡∂ 2).symm y) ∈ d.source ∩ U := by
    rw [OpenPartialHomeomorph.extend_source, OpenPartialHomeomorph.extend_coe_symm] at hsource
    change D.symm ((𝓡∂ 2).symm y) ∈ D.source at hsource
    rw [d.restr_source' U hU] at hsource
    exact hsource
  have hpV : (𝓡∂ 2).symm y ∈ V := by
    have hp := hdsource.2.2
    have hptarget : (𝓡∂ 2).symm y ∈ d.target := by
      have hyt := hy
      rw [OpenPartialHomeomorph.extend_target] at hyt
      have h := hyt.1
      change (𝓡∂ 2).symm y ∈ (d.restr U).target at h
      rw [d.restr_target U] at h
      exact h.1
    change d (d.symm ((𝓡∂ 2).symm y)) ∈ V at hp
    rw [d.right_inv hptarget] at hp
    exact hp
  have hp : (((𝓡∂ 2).symm y).1, (0 : Normal α x)) ∈
      (localThickening α x hα hα1 hx).source := hpV
  change C (annulusCylinderPosition c
    ((boundaryChart (Real.artanh c) a).symm ((𝓡∂ 2).symm y))) = _
  rw [hceq, annulusCylinderPosition_shift hc hc1, annulusCylinderShift_chart]
  rw [ambientChart_surface_normalForm α a x hα hα1 hx _ hp, hinv]
  rfl

/-- Global genuine immersion on the standard shifted half-cylinder. -/
theorem annulusCylinderPosition_isImmersion {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    Manifold.IsImmersion (𝓡∂ 2) 𝓘(ℝ, Ambient) 2 (annulusCylinderPosition c) := by
  apply Manifold.IsImmersionOfComplement.isImmersion (F := EuclideanSpace ℝ (Fin 1))
  intro q
  exact (annulusCylinderPosition_isImmersionAtOfComplement hc hc1 q).trans_F
    (normalEquiv (Real.arccos c) (extChartAt (𝓡∂ 2) q q)
      (Real.arccos_nonneg c) (Real.arccos_lt_pi_div_two.mpr hc)
      (chartAt (EuclideanHalfSpace 2) q q).property)

/-- The position, with its immersion property proved rather than assumed. -/
def annulusC2Immersion (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    HigherCodimensionImmersionCoordinates.C2Immersion 3
      (M := HalfCylinder (Real.artanh c)) (𝓡∂ 2) where
  toFun := annulusCylinderPosition c
  isImmersion := annulusCylinderPosition_isImmersion hc hc1


/-- The actual pullback metric of the assembled article immersion. -/
theorem annulusC2Immersion_pullbackInner {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (q : HalfCylinder (Real.artanh c)) (v w : Model2) :
    HigherCodimensionImmersionPullbackMetric.pullbackInner (annulusC2Immersion c hc hc1)
      q v w = annulusRadius c q.1 ^ 2 * (v 0 * w 0 + v 1 * w 1) := by
  apply (HigherCodimensionImmersionPullbackMetric.pullbackInner_apply
    (annulusC2Immersion c hc hc1) q
    (show TangentSpace (𝓡∂ 2) q from v)
    (show TangentSpace (𝓡∂ 2) q from w)).trans
  change inner ℝ (show Ambient from
    mfderiv (𝓡∂ 2) 𝓘(ℝ, Ambient) (annulusCylinderPosition c) q v)
    (show Ambient from mfderiv (𝓡∂ 2) 𝓘(ℝ, Ambient) (annulusCylinderPosition c) q w) = _
  rw [annulusCylinderPosition_mfderiv hc hc1]
  change inner ℝ (fderiv ℝ (fun y : Model2 =>
    MazetMendesParametrization.position (Real.arccos c) (y 0) (y 1))
    (extChartAt (𝓡∂ 2) q q) v)
    (fderiv ℝ (fun y : Model2 => MazetMendesParametrization.position
      (Real.arccos c) (y 0) (y 1)) (extChartAt (𝓡∂ 2) q q) w) = _
  rw [MazetMendesManifoldDifferential.reading_fderiv,
    MazetMendesManifoldDifferential.reading_fderiv]
  have h := MazetMendesDifferential.inner_fderiv (Real.arccos c)
    ((extChartAt (𝓡∂ 2) q q) 0, (extChartAt (𝓡∂ 2) q q) 1) (v 0, v 1) (w 0, w 1)
  rw [MazetMendesDifferential.fderiv_position_apply,
    MazetMendesDifferential.fderiv_position_apply] at h
  have h0 : extChartAt (𝓡∂ 2) q q 0 = (q.1 : ℝ) - Real.artanh c := rfl
  rw [h0, ← annulusRadius_shift hc hc1, sub_add_cancel] at h
  exact h


end SteklovLean.Realization.Finite


