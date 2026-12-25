module

public import SteklovLean.Realization.Finite.BoundaryForceNativeRate
public import SteklovLean.Realization.Finite.BoundaryHeightNeighborhoodRate

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.decEq

/-- On one FIXED OPEN neighborhood of any original positive native-separated
base point, the COMPLETE actual boundary force family has the source rate.
All boundedness and compact angular/waist carriers are conclusions. -/
theorem doublingBoundaryForce_open_neighborhood_source_rate {I J : Type*}
    [Fintype I] [Fintype J] (y0 : FiniteDoublingCoordinates I J)
    (hpos : ∀ j, 0 < doublingBoundaryWeight y0 j)
    (hinj : Function.Injective (fun j => (doublingBoundaryAngle y0 j : AddCircle (2*Real.pi)))) :
    ∃ U : Set (FiniteDoublingCoordinates I J), IsOpen U ∧ y0 ∈ U ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ y ∈ U, ∀ hdom : ∀ i, Real.artanh (realizationCriticalParameter d) <
          realizationCriticalHeight d+doublingOffset y i,
        ∀ j : J, |finiteDoublingBoundaryForce d
          (criticalFiniteDoublingData d y hdom) j-limitingDoublingBoundaryForce y j| ≤ C*d := by
  classical
  have hfull : ∀ i, ContinuousAt (fun y : FiniteDoublingCoordinates I J => doublingFullWeight y i) y0 := by
    intro i; unfold doublingFullWeight; fun_prop
  have hboundary : ∀ j, ContinuousAt (fun y : FiniteDoublingCoordinates I J => doublingBoundaryWeight y j) y0 := by
    intro j; unfold doublingBoundaryWeight; fun_prop
  have hoffset : ∀ i, ContinuousAt (fun y : FiniteDoublingCoordinates I J => doublingOffset y i) y0 := by
    intro i; unfold doublingOffset; fun_prop
  obtain ⟨M,hM,hmbound⟩ := finiteRealParameters_eventually_bounded hoffset
  obtain ⟨Wf,hWf,hfbound⟩ := finiteRealParameters_eventually_bounded hfull
  obtain ⟨Wb,hWb,hbbound⟩ := finiteRealParameters_eventually_bounded hboundary
  obtain ⟨L,hL,hLpos,hlbound⟩ := finitePositiveParameters_compact_neighborhood hboundary hpos
  obtain ⟨K,V,hK,hKsub,hV,hy0,hangle⟩ := doublingBoundaryAngles_open_compact_chart y0 hinj
  have hcontinuous : ∀ j, ContinuousAt (fun y : FiniteDoublingCoordinates I J =>
      (doublingBoundaryAngle y j : AddCircle (2*Real.pi))) y0 := by
    intro j
    apply ContinuousAt.comp (g := fun t : ℝ => (t : AddCircle (2*Real.pi)))
    · exact (AddCircle.continuous_mk' (2*Real.pi)).continuousAt
    · unfold doublingBoundaryAngle; fun_prop
  have hinjective := finiteCentres_eventually_injective
    (fun y : FiniteDoublingCoordinates I J => fun j =>
      (doublingBoundaryAngle y j : AddCircle (2*Real.pi))) y0 hcontinuous hinj
  have hgood : ∀ᶠ y : FiniteDoublingCoordinates I J in 𝓝 y0,
      Function.Injective (fun j => (doublingBoundaryAngle y j : AddCircle (2*Real.pi))) ∧
      y ∈ V ∧ (∀ i, |doublingOffset y i| ≤ M) ∧
      (∀ i, |doublingFullWeight y i| ≤ Wf) ∧
      (∀ j, |doublingBoundaryWeight y j| ≤ Wb) ∧
      (∀ j, doublingBoundaryWeight y j ∈ L) := by
    filter_upwards [hinjective,hV.mem_nhds hy0,hmbound,hfbound,hbbound,hlbound] with y hi hy hm hf hb hl
    exact ⟨hi,hy,hm,hf,hb,hl⟩
  obtain ⟨U,hU,hUopen,hyU⟩ := mem_nhds_iff.mp hgood
  obtain ⟨C,hC,hbound⟩ := criticalBoundaryForce_uniform_linear_rate
    (I := I) (J := J) hM (add_nonneg hWf hWb) hK hKsub hL hLpos
  refine ⟨U,hUopen,hyU,C,hC,?_⟩
  filter_upwards [hbound] with d hd
  intro y hy hdom j
  obtain ⟨hi,hyV,hm,hf,hb,hl⟩ := hU hy
  exact hd y hdom hi hm (fun i => (hf i).trans (by linarith))
    (fun k => (hb k).trans (by linarith)) hl j (fun k hk => hangle y hyV j k hk)

/-- The literal source regular-polygon point therefore has a fixed open
neighborhood with the COMPLETE boundary force value-rate estimate. -/
theorem regularPolygonBoundaryForce_open_neighborhood_source_rate (gamma b : ℕ)
    [NeZero gamma] [NeZero b] :
    ∃ U : Set (FiniteDoublingCoordinates (ZMod gamma) (ZMod b)),
      IsOpen U ∧ regularPolygonDoublingCoordinates gamma b ∈ U ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ y ∈ U, ∀ hdom : ∀ i, Real.artanh (realizationCriticalParameter d) <
          realizationCriticalHeight d+doublingOffset y i,
        ∀ j : ZMod b, |finiteDoublingBoundaryForce d
          (criticalFiniteDoublingData d y hdom) j-limitingDoublingBoundaryForce y j| ≤ C*d := by
  obtain ⟨U,hU,hpoint,C,hC,hbound⟩ := doublingBoundaryForce_open_neighborhood_source_rate
    (regularPolygonDoublingCoordinates gamma b)
    (regularPolygonDoublingCoordinates_positive gamma b).2 (regularPolygonPhase_injective b)
  refine ⟨U,hU,hpoint,C,hC,?_⟩
  filter_upwards [hbound] with d hd
  intro y hy hdom j
  have hh := hd y hy hdom j
  have he (a e : DecidableEq (ZMod b)) :
      @limitingDoublingBoundaryForce (ZMod gamma) (ZMod b) inferInstance a y j =
      @limitingDoublingBoundaryForce (ZMod gamma) (ZMod b) inferInstance e y j :=
    congrArg (fun dec : DecidableEq (ZMod b) =>
      @limitingDoublingBoundaryForce (ZMod gamma) (ZMod b) inferInstance dec y j)
      (Subsingleton.elim _ _)
  rw [he _ (ZMod.decidableEq b)] at hh
  exact hh


/-- A fixed positive-radius CLOSED ball in the ORIGINAL constrained input
chart enters the actual M_d carrier and has the boundary force output source rate.
Moving-pole membership is concluded, not assumed. -/
theorem polygonDoublingBoundaryForce_fixed_ball_source_rate (gamma b : ℕ)
    [NeZero gamma] [NeZero b] :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ v : DoublingInputVariations gamma b, ‖v‖ ≤ r →
        ∃ z : AdmissibleCriticalDoublingCoordinates gamma b d,
          z.1 = polygonDoublingInputChart gamma b v ∧
          ∀ j : FreeReflectionIndex b,
            |(criticalDoublingResidualMap d z).2.2.2.2 j-
              (limitingDoublingResidualMap gamma b (polygonDoublingInputChart gamma b v)).2.2.2.2 j| ≤
                C*d := by
  obtain ⟨U,hU,hpoint,C,hC,hbound⟩ := regularPolygonBoundaryForce_open_neighborhood_source_rate gamma b
  obtain ⟨R,hR,hcarrier⟩ := polygonDoublingInputChart_eventually_map_ball gamma b
  have hchart : ∀ᶠ v : DoublingInputVariations gamma b in 𝓝 0,
      polygonDoublingInputChart gamma b v ∈ U := by
    have hh := (polygonDoublingInputChart_continuous gamma b).continuousAt (x := (0 : DoublingInputVariations gamma b))
    have hp : polygonDoublingInputChart gamma b (0 : DoublingInputVariations gamma b) ∈ U := by
      simpa only [polygonDoublingInputChart_zero] using hpoint
    exact hh.eventually (hU.mem_nhds hp)
  obtain ⟨epsilon,hepsilon,hball⟩ := Metric.mem_nhds_iff.mp hchart
  refine ⟨min R (epsilon/2),C,lt_min hR (by positivity),hC,?_⟩
  filter_upwards [hcarrier,hbound] with d hdom hd
  intro v hv
  obtain ⟨z,hz⟩ := hdom v (hv.trans (min_le_left _ _))
  refine ⟨z,hz,?_⟩
  have hvU : polygonDoublingInputChart gamma b v ∈ U := by
    apply hball
    rw [Metric.mem_ball,dist_zero_right]
    exact (hv.trans (min_le_right _ _)).trans_lt (by linarith)
  have hzU : z.1 ∈ U := by rw [hz]; exact hvU
  intro j
  rw [← hz]
  exact hd z.1 hzU z.2.2.2 j.1

end SteklovLean.Realization.Finite


