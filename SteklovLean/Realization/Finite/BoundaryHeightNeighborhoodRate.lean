module

public import SteklovLean.Realization.Finite.BoundaryAngleCompactCharts
public import SteklovLean.Realization.Finite.BoundaryHeightResidualRate
public import SteklovLean.Realization.Finite.DoublingInputChart

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Finitely many continuous real parameters are uniformly bounded on one neighborhood. -/
theorem finiteRealParameters_eventually_bounded {X I : Type*} [TopologicalSpace X]
    [Fintype I] {f : I → X → ℝ} {x : X} (hf : ∀ i, ContinuousAt (f i) x) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ y in 𝓝 x, ∀ i, |f i y| ≤ M := by
  classical
  refine ⟨∑ i, (|f i x|+1),Finset.sum_nonneg (fun i _ => by positivity),?_⟩
  have he : ∀ i, ∀ᶠ y in 𝓝 x, |f i y| < |f i x|+1 := fun i =>
    (hf i).abs.tendsto.eventually_lt_const (by linarith)
  filter_upwards [Filter.eventually_all.mpr he] with y hy
  intro i
  exact (hy i).le.trans (Finset.single_le_sum (f := fun k => |f k x|+1) (fun k _ => by positivity) (Finset.mem_univ i))

/-- A finite positive continuous family lies in one compact positive carrier nearby. -/
theorem finitePositiveParameters_compact_neighborhood {X I : Type*} [TopologicalSpace X]
    [Fintype I] {f : I → X → ℝ} {x : X} (hf : ∀ i, ContinuousAt (f i) x)
    (hpos : ∀ i, 0 < f i x) :
    ∃ L : Set ℝ, IsCompact L ∧ (∀ w ∈ L, 0 < w) ∧ ∀ᶠ y in 𝓝 x, ∀ i, f i y ∈ L := by
  let L := ⋃ i, Icc (f i x/2) (f i x+1)
  refine ⟨L,isCompact_iUnion (fun i => isCompact_Icc),?_,?_⟩
  · intro w hw
    obtain ⟨i,hi⟩ := mem_iUnion.mp hw
    exact lt_of_lt_of_le (by linarith [hpos i]) hi.1
  · have he : ∀ i, ∀ᶠ y in 𝓝 x, f i y ∈ Ioo (f i x/2) (f i x+1) := by
      intro i
      exact (hf i).eventually (isOpen_Ioo.mem_nhds (by constructor <;> linarith [hpos i]))
    filter_upwards [Filter.eventually_all.mpr he] with y hy
    intro i
    exact mem_iUnion.mpr ⟨i,⟨(hy i).1.le,(hy i).2.le⟩⟩

/-- On one FIXED OPEN neighborhood of any original positive native-separated
base point, the COMPLETE actual boundary height family has the source rate.
All boundedness and compact angular/waist carriers are conclusions. -/
theorem doublingBoundaryHeight_open_neighborhood_source_rate {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq J] (y0 : FiniteDoublingCoordinates I J)
    (hpos : ∀ j, 0 < doublingBoundaryWeight y0 j)
    (hinj : Function.Injective (fun j => (doublingBoundaryAngle y0 j : AddCircle (2*Real.pi)))) :
    ∃ U : Set (FiniteDoublingCoordinates I J), IsOpen U ∧ y0 ∈ U ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ y ∈ U, ∀ hdom : ∀ i, Real.artanh (realizationCriticalParameter d) <
          realizationCriticalHeight d+doublingOffset y i,
        ∀ j : J, |finiteDoublingBoundaryHeightResidual (doublingVarsigma y) d
          (criticalFiniteDoublingData d y hdom) j-limitingDoublingBoundaryHeight y j| ≤ C*d*Real.log (1/d) := by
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
  have hgood : ∀ᶠ y : FiniteDoublingCoordinates I J in 𝓝 y0,
      y ∈ V ∧ (∀ i, |doublingOffset y i| ≤ M) ∧
      (∀ i, |doublingFullWeight y i| ≤ Wf) ∧
      (∀ j, |doublingBoundaryWeight y j| ≤ Wb) ∧
      (∀ j, doublingBoundaryWeight y j ∈ L) := by
    filter_upwards [hV.mem_nhds hy0,hmbound,hfbound,hbbound,hlbound] with y hy hm hf hb hl
    exact ⟨hy,hm,hf,hb,hl⟩
  obtain ⟨U,hU,hUopen,hyU⟩ := mem_nhds_iff.mp hgood
  obtain ⟨C,hC,hbound⟩ := criticalBoundaryHeightResidual_coordinates_source_rate
    (I := I) (J := J) hM (add_nonneg hWf hWb) hK hKsub hL hLpos
  refine ⟨U,hUopen,hyU,C,hC,?_⟩
  filter_upwards [hbound] with d hd
  intro y hy hdom j
  obtain ⟨hyV,hm,hf,hb,hl⟩ := hU hy
  exact hd y hdom hm (fun i => (hf i).trans (by linarith))
    (fun k => (hb k).trans (by linarith)) hl j (fun k hk => hangle y hyV j k hk)

/-- The literal source regular-polygon point therefore has a fixed open
neighborhood with the COMPLETE boundary height value-rate estimate. -/
theorem regularPolygonBoundaryHeight_open_neighborhood_source_rate (gamma b : ℕ)
    [NeZero gamma] [NeZero b] :
    ∃ U : Set (FiniteDoublingCoordinates (ZMod gamma) (ZMod b)),
      IsOpen U ∧ regularPolygonDoublingCoordinates gamma b ∈ U ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ y ∈ U, ∀ hdom : ∀ i, Real.artanh (realizationCriticalParameter d) <
          realizationCriticalHeight d+doublingOffset y i,
        ∀ j : ZMod b, |finiteDoublingBoundaryHeightResidual (doublingVarsigma y) d
          (criticalFiniteDoublingData d y hdom) j-limitingDoublingBoundaryHeight y j| ≤ C*d*Real.log (1/d) := by
  apply doublingBoundaryHeight_open_neighborhood_source_rate
  · exact (regularPolygonDoublingCoordinates_positive gamma b).2
  · exact regularPolygonPhase_injective b

/-- A fixed positive-radius CLOSED ball in the ORIGINAL constrained input
chart enters the actual M_d carrier and has the boundary output source rate.
Moving-pole membership is concluded, not assumed. -/
theorem polygonDoublingBoundaryHeight_fixed_ball_source_rate (gamma b : ℕ)
    [NeZero gamma] [NeZero b] :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ v : DoublingInputVariations gamma b, ‖v‖ ≤ r →
        ∃ z : AdmissibleCriticalDoublingCoordinates gamma b d,
          z.1 = polygonDoublingInputChart gamma b v ∧
          ∀ j : EvenReflectionIndex b,
            |(criticalDoublingResidualMap d z).2.1 j-
              (limitingDoublingResidualMap gamma b (polygonDoublingInputChart gamma b v)).2.1 j| ≤
                C*d*Real.log (1/d) := by
  obtain ⟨U,hU,hpoint,C,hC,hbound⟩ := regularPolygonBoundaryHeight_open_neighborhood_source_rate gamma b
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


