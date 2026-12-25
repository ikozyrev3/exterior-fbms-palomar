module

public import SteklovLean.Realization.Finite.AnnulusFilling
public import SteklovLean.Realization.Finite.AnnulusPuncturedDisk

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Filter Topology Manifold
open scoped Manifold Topology
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)
open FinitePunctureValueGluing FinitePunctureTopology
open HuberOssermanBridge

def cylinderFilledCoordinate (T : ℝ) : Filling (M := HalfCylinder T) (J := Unit) → ℂ :=
  Sum.elim (fun p => cylinderPunctureCoordCircle p.1 p.2) (fun _ => 0)

theorem cylinderFilledCoordinate_chart (T : ℝ) (z : Disk (cylinderSingleEndRadii T) ()) :
    cylinderFilledCoordinate T (filledChartInverse (cylinderSingleEndCharts T) () z) = z := by
  by_cases hz : (z : ℂ) = 0
  · simp [hz, cylinderFilledCoordinate, puncture]
  · rw [filledChartInverse_of_ne _ _ hz]
    have ht : (z : ℂ) ∈ (cylinderSingleEndCharts T ()).target := by
      rw [(cylinderSingleEndGeometry T).target_eq]
      exact ⟨z.2, by simpa using hz⟩
    have hs := (cylinderSingleEndCharts T ()).map_target ht
    have hs' : (cylinderSingleEndCharts T ()).symm z ∈ FraserSargentEndChart.tail T T := by
      simpa only [cylinderSingleEndCharts, FraserSargentEndChart.chart_source] using hs
    have he := (cylinderSingleEndCharts T ()).right_inv ht
    change cylinderPunctureCoordCircle _ _ = _
    exact (FraserSargentEndChart.chart_apply T T le_rfl _ hs').symm.trans he

theorem cylinderFilledCoordinate_continuous (T : ℝ) :
    letI := cylinderFilledTopology T
    Continuous (cylinderFilledCoordinate T) := by
  letI := cylinderFilledTopology T
  apply (FinitePunctureTopology.continuous_iff _ _
    (cylinderSingleEndGeometry T).radius_pos _).mpr
  constructor
  · exact (continuous_subtype_val.comp (closedCylinderPuncture_continuous T))
  · intro l
    cases l
    have he : (fun z : Disk (cylinderSingleEndRadii T) () =>
        cylinderFilledCoordinate T (filledChartInverse (cylinderSingleEndCharts T) () z)) =
        Subtype.val := funext (cylinderFilledCoordinate_chart T)
    rw [he]
    exact continuous_subtype_val

/-- The extended coordinate takes values in the actual closed disk. -/
def cylinderFilledDiskMap (T : ℝ) :
    Filling (M := HalfCylinder T) (J := Unit) →
      ↥(Metric.closedBall (0 : ℂ) (Real.exp (-T))) := fun x =>
  ⟨cylinderFilledCoordinate T x, by
    cases x with
    | inl p =>
      simpa only [Metric.mem_closedBall, dist_zero_right, cylinderFilledCoordinate,
        Sum.elim_inl, closedCylinderPuncture] using (closedCylinderPuncture T p).2.2
    | inr l =>
      simpa [cylinderFilledCoordinate, Metric.mem_closedBall] using (Real.exp_pos (-T)).le⟩

theorem cylinderFilledDiskMap_bijective (T : ℝ) :
    Function.Bijective (cylinderFilledDiskMap T) := by
  constructor
  · intro x y h
    have he := congrArg Subtype.val h
    cases x with
    | inl p =>
      cases y with
      | inl q =>
        congr 1
        apply closedCylinderPuncture_injective T
        exact Subtype.ext he
      | inr l =>
        exact False.elim (cylinderPunctureCoordCircle_ne_zero p.1 p.2 he)
    | inr l =>
      cases y with
      | inl q =>
        exact False.elim (cylinderPunctureCoordCircle_ne_zero q.1 q.2 he.symm)
      | inr k => cases l; cases k; rfl
  · intro z
    by_cases hz : (z : ℂ) = 0
    · refine ⟨puncture (), ?_⟩
      apply Subtype.ext
      exact hz.symm
    · let w : ClosedPunctureDisk T := ⟨z, hz, by
        simpa only [Metric.mem_closedBall, dist_zero_right] using z.2⟩
      refine ⟨ofOriginal (closedCylinderPunctureInv T w), ?_⟩
      apply Subtype.ext
      have he := congrArg (fun v : ClosedPunctureDisk T => (v : ℂ))
        (closedCylinderPunctureInv_right T w)
      exact he

/-- The glued smooth filling is topologically the closed disk, retaining
its original circle boundary and adding only the centre. -/
def cylinderFilledDiskHomeomorph (T : ℝ) :
    letI := cylinderFilledTopology T
    Filling (M := HalfCylinder T) (J := Unit) ≃ₜ
      ↥(Metric.closedBall (0 : ℂ) (Real.exp (-T))) := by
  letI := cylinderFilledTopology T
  letI := cylinderFilled_compact T
  let e := Equiv.ofBijective (cylinderFilledDiskMap T) (cylinderFilledDiskMap_bijective T)
  exact Continuous.homeoOfEquivCompactToT2
    (f := e) ((cylinderFilledCoordinate_continuous T).subtype_mk _)


end SteklovLean.Realization.Finite


