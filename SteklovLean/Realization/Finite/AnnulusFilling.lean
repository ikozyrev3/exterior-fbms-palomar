module

public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import SteklovLean.FinitePunctureStandingGeometry
public import SteklovLean.FraserSargentEndChart
public import SteklovLean.FraserSargentHalfCylinderCharts

@[expose] public section

/-! Constructed single-puncture filling of the actual cylinder. All compact
core, truncation and proper-puncture hypotheses are proved from its charts.
No compactification conclusion is supplied by the caller. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Filter Topology Manifold
open scoped ContDiff Manifold Topology
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)
open FraserSargentEndChart
open FinitePunctureStandingGeometry FinitePunctureCompactness
open FinitePunctureValueGluing FinitePunctureTopology

def cylinderSingleEndCharts (T : ℝ) : Unit → OpenPartialHomeomorph (HalfCylinder T) ℂ :=
  fun _ => chart T T le_rfl

def cylinderSingleEndRadii (T : ℝ) : Unit → ℝ := fun _ => Real.exp (-T)
def cylinderSingleEndTruncation (T : ℝ) : Unit → ℝ := fun _ => Real.exp (-(T + 1))

theorem cylinderSingleEnd_truncatedCore (T : ℝ) :
    truncatedCore (cylinderSingleEndCharts T) (cylinderSingleEndTruncation T) =
      {q : HalfCylinder T | (q.1 : ℝ) ≤ T + 1} := by
  ext q
  change (∀ l : Unit, q ∈ (chart T T le_rfl).source →
    Real.exp (-(T + 1)) ≤ ‖chart T T le_rfl q‖) ↔ (q.1 : ℝ) ≤ T + 1
  constructor
  · intro h
    by_cases hq : T < (q.1 : ℝ)
    · have hs : q ∈ (chart T T le_rfl).source := by rwa [chart_source]
      have hn := h () hs
      rw [norm_chart T T le_rfl q hq] at hn
      have he := Real.exp_le_exp.mp hn
      linarith
    · linarith
  · intro h _ hs
    have hq : T < (q.1 : ℝ) := by rwa [chart_source] at hs
    rw [norm_chart T T le_rfl q hq]
    exact Real.exp_le_exp.mpr (by linarith)

/-- The full standing end geometry is constructed, not postulated. -/
def cylinderSingleEndGeometry (T : ℝ) :
    StandingEndGeometry (cylinderSingleEndCharts T) (cylinderSingleEndRadii T) where
  radius_pos := fun _ => Real.exp_pos _
  target_eq := fun _ => chart_target T T le_rfl
  source_disjoint := by
    intro l k h
    exact (h (Subsingleton.elim l k)).elim
  core := {q : HalfCylinder T | (q.1 : ℝ) ≤ T}
  core_compact := FraserSargentProperEmbedding.isCompact_time_truncation T T
  boundary_subset_core := by
    intro q hq
    have ht := (FraserSargentHalfCylinderCharts.isBoundaryPoint_iff T q).mp hq
    change (q.1 : ℝ) ≤ T
    exact ht.le
  outside_core_eq := by
    ext q
    simp [cylinderSingleEndCharts, chart_source, tail, not_le]
  truncationRadius := cylinderSingleEndTruncation T
  truncationRadius_pos := fun _ => Real.exp_pos _
  truncationRadius_lt := fun _ => Real.exp_lt_exp.mpr (by linarith)
  truncatedCore_compact := by
    rw [cylinderSingleEnd_truncatedCore]
    exact FraserSargentProperEmbedding.isCompact_time_truncation T (T + 1)
  atInfinity := fun q _ => chart_atInfinity T T le_rfl q

/-- The topology is the existing finite-puncture gluing topology on the
actual source plus one new point. -/
@[instance_reducible] def cylinderFilledTopology (T : ℝ) : TopologicalSpace (Filling (M := HalfCylinder T) (J := Unit)) :=
  fillingTopology (cylinderSingleEndCharts T) (cylinderSingleEndRadii T)

theorem cylinderFilled_compact (T : ℝ) :
    letI : TopologicalSpace (Filling (M := HalfCylinder T) (J := Unit)) := cylinderFilledTopology T
    CompactSpace (Filling (M := HalfCylinder T) (J := Unit)) :=
  (cylinderSingleEndGeometry T).compactSpace_filling

theorem cylinderFilled_hausdorff (T : ℝ) :
    letI : TopologicalSpace (Filling (M := HalfCylinder T) (J := Unit)) := cylinderFilledTopology T
    T2Space (Filling (M := HalfCylinder T) (J := Unit)) :=
  (cylinderSingleEndGeometry T).t2Space_filling


/-- The retained original source is precisely the complement of the new centre. -/
theorem cylinderFilled_original_range (T : ℝ) :
    range (ofOriginal : HalfCylinder T → Filling (M := HalfCylinder T) (J := Unit)) =
      {(puncture () : Filling (M := HalfCylinder T) (J := Unit))}ᶜ := by
  ext x
  cases x with
  | inl p => simp [ofOriginal, puncture]
  | inr l => cases l; simp [ofOriginal, puncture]


end SteklovLean.Realization.Finite


