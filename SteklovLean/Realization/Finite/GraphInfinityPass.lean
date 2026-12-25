module

public import SteklovLean.Realization.Finite.GraphLpRecurrence
public import SteklovLean.Realization.Finite.SourceGraphChartSmoothness

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.HigherCodimensionImmersionPullbackMetric
end SteklovLean.HigherCodimensionImmersionPullbackMetric

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal NNReal
namespace SteklovLean.Realization.Finite

/-- The unbounded dyadic exponents used by the actual constructed iteration. -/
theorem graph_dyadic_exponents_tendsto : Tendsto (fun n : ℕ ↦ 2*2^n) atTop atTop := by
  apply tendsto_atTop_mono (fun n ↦ show n ≤ 2*2^n by have := n.lt_two_pow_self; omega) tendsto_id


/-- On an actual open plane region, continuity upgrades the AE bound to
every point, using positivity of Lebesgue measure on neighborhoods. -/
theorem continuousOn_enorm_le_of_ae {u : ℂ → ℝ} {s : Set ℂ} (hs : IsOpen s)
    (hu : ContinuousOn u s) (M : ℝ≥0∞)
    (hae : ∀ᵐ z ∂(volume : Measure ℂ).restrict s, ‖u z‖ₑ ≤ M) :
    ∀ z ∈ s, ‖u z‖ₑ ≤ M := by
  intro z hz
  by_contra hn
  have hgt : M < ‖u z‖ₑ := lt_of_not_ge hn
  have hN : {w : ℂ | M < ‖u w‖ₑ} ∈ 𝓝 z :=
    (hu.continuousAt (hs.mem_nhds hz)).enorm.eventually (Ioi_mem_nhds hgt)
  have hpos := (volume : Measure ℂ).measure_pos_of_mem_nhds
    (inter_mem (hs.mem_nhds hz) hN)
  have hglobal := (ae_restrict_iff' hs.measurableSet).mp hae
  have hzero : volume (s ∩ {w : ℂ | M < ‖u w‖ₑ}) = 0 := by
    have hh : ∀ᵐ w ∂(volume : Measure ℂ), ¬(w ∈ s ∧ M < ‖u w‖ₑ) :=
      hglobal.mono (fun w hw hbad ↦ not_lt_of_ge (hw hbad.1) hbad.2)
    simpa only [ae_iff, not_not, mem_inter_iff, mem_setOf_eq] using! hh
  exact (ne_of_gt hpos) hzero

theorem RegularGraphEndPresentation.directional_L2_lt_top
    {M : Type*} [TopologicalSpace M] {X : M → ExteriorAmbient}
    (G : RegularGraphEndPresentation X) {K : Set ℂ} (hK : IsCompact K)
    (hKs : K ⊆ {z : ℂ | G.radius < ‖z‖}) (v : ℂ) :
    eLpNorm (fun z ↦ fderiv ℝ G.height z v) 2 (volume.restrict K) < (∞ : ℝ≥0∞) := by
  have hu := ((G.height_smooth.fderiv_of_isOpen (isOpen_complexExterior G.radius)
    (m := ∞) (by simp)).clm_apply (contDiffOn_const (c := v))).continuousOn
  have hi := ((hu.norm.pow 2).mono hKs).integrableOn_compact (μ := (volume : Measure ℂ)) hK
  have hmeas := (hu.mono hKs).aestronglyMeasurable (μ := (volume : Measure ℂ))
    hK.measurableSet
  have he := measure_eLpNorm_two_sq_eq_integral (volume.restrict K)
    (fun z ↦ fderiv ℝ G.height z v) hmeas hi
  apply lt_top_iff_ne_top.mpr
  intro htop
  have hh : (∞ : ℝ≥0∞) = ENNReal.ofReal (∫ z in K, ‖fderiv ℝ G.height z v‖^2) := by
    simpa only [htop, ENNReal.top_pow (by decide : (2 : ℕ) ≠ 0)] using! he
  exact ENNReal.ofReal_ne_top hh.symm

open Bundle Manifold
open scoped Manifold
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))


end SteklovLean.Realization.Finite


