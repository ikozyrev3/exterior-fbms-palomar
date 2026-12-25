module

public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.ODE.ExistUnique
public import SteklovLean.Realization.Finite.BridgeFullAreaPhysical
public import SteklovLean.Realization.Finite.BridgeMovingDisk
public import SteklovLean.Realization.Finite.BridgeMovingHeight
public import SteklovLean.Realization.Finite.ScaledHolderOpenRestriction

@[expose] public section

noncomputable section
open Set Filter Metric Function Manifold
open scoped Topology ContDiff Manifold
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder FraserSargentProperEmbedding MazetMendesHalfCylinder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- The round annulus expressed in orthonormal coordinates on the product. -/
def tangentRing (r : ℝ) : Set (ℝ × ℝ) :=
  {x | r ≤ physicalRadiusFlatDisplacement x ∧ physicalRadiusFlatDisplacement x ≤ 2*r}

theorem tangentRing_uniqueDiffOn {r : ℝ} (hr : 0 < r) : UniqueDiffOn ℝ (tangentRing r) := by
  let S := tangentRing r
  have hs : UniqueDiffOn ℝ S := by
    have hh := (Complex.equivRealProdCLM.symm.uniqueDiffOn_preimage_iff).2
      (closedAnnulus_uniqueDiffOn (E := ℂ) hr (by linarith : r < 2*r))
    convert hh using 1
    ext x
    change (r ≤ physicalRadiusFlatDisplacement x ∧ physicalRadiusFlatDisplacement x ≤ 2*r) ↔
      (r ≤ ‖Complex.equivRealProdCLM.symm x‖ ∧ ‖Complex.equivRealProdCLM.symm x‖ ≤ 2*r)
    simp [Complex.equivRealProdCLM_symm_apply,Complex.norm_def,Complex.normSq_apply,
      physicalRadiusFlatDisplacement,pow_two]
  exact hs

/-- At all moving full poles in the source strip the graph factor
has the required quadratic rate. One inverse works at every scale. -/
theorem fullBaseDensity_moving {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      let c := realizationCriticalParameter d
      ∀ p : HalfCylinder (Real.artanh c), |(p.1 : ℝ)-realizationCriticalHeight d| ≤ 1 →
        let L := annulusRadius c p.1
        1 ≤ L ∧ ∃ Q : ℝ × ℝ → ℝ × ℝ,
          let G := fun w => extChartAt (𝓡∂ 2) p p + increment (Q w)
          let B := fun w => height c p (G w)
          Q 0 = 0 ∧ B 0 = 0 ∧ fderiv ℝ B 0 = 0 ∧
          ∀ r : ℝ, 0 < r → r < η →
            let g := invFunOn (physicalRadiusNormalizedCoordinates p.1) (Metric.ball 0 (16*(r/L)))
            let S := Metric.ball (0:ℝ × ℝ) (3*r)
            let W := fun x => fullBaseDensity B x - 1
            (∀ w ∈ S, tangentProjection c p (G w) = w ∧ Q w = g (L⁻¹ • w) ∧ 0 < G w 0) ∧
            MemScaledHolder S 4 α r W ∧ scaledHolderNorm S 4 α r W ≤ C*r^2 ∧
            MemScaledHolder (tangentRing r) 4 α r W ∧
            scaledHolderNorm (tangentRing r) 4 α r W ≤ C*r^2 := by
  obtain ⟨η,C,hη,hC,hbound⟩ := fullBaseDensity_physical ha ha1
  have hcont : Continuous (fun d => neckScale (realizationCriticalParameter d)) := by
    unfold neckScale realizationCriticalParameter
    fun_prop
  have hn := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  refine ⟨η,C,hη,hC,?_⟩
  filter_upwards [high_centres hη,small_inverse_radius hη,hn.eventually (Metric.ball_mem_nhds _ hη),
    self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with d hh hi hnear hd hd1
  intro c p hp L
  have hc := realizationCriticalParameter_mem_Ioo (d := d) ⟨hd,hd1⟩
  obtain ⟨hu,hb,hL⟩ := hh p.1 hp
  obtain ⟨Q,h0,hB,hD,hq⟩ := hbound c hc.1 hc.2 p hnear hb (hi _ hp)
  refine ⟨hL,Q,h0,hB,hD,?_⟩
  intro r hr hrt g S W
  obtain ⟨hg,hm,hnorm⟩ := hq r hr hrt
  have hs : tangentRing r ⊆ S := by
    intro x hx
    rw [mem_ball,dist_zero_right]
    exact (physicalRadiusFlatDisplacement_norm_bounds x).1.trans_lt
      (hx.2.trans_lt (by linarith only [hr]))
  have huniq := tangentRing_uniqueDiffOn hr
  refine ⟨?_,hm,hnorm,memScaledHolder_subset huniq isOpen_ball.uniqueDiffOn hs hm,
    (scaledHolderNorm_subset_le huniq isOpen_ball.uniqueDiffOn hs hm).trans hnorm⟩
  intro w hw
  obtain ⟨he,he',hsmall⟩ := hg w hw
  refine ⟨he,he',?_⟩
  have hfst : |(Q w).1| < 1 := by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le _).trans_lt hsmall
  change 0 < (p.1 : ℝ) - Real.artanh (realizationCriticalParameter d) + (Q w).1
  linarith only [hu,(abs_lt.mp hfst).1]

end SteklovLean.Realization.Finite.BridgeScale
