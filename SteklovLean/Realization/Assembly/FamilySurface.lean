module

public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Logic.Equiv.Bool
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Topology.Separation.Connected
public import Mathlib.Topology.UniformSpace.Dini
public import SteklovLean.Realization.Flux.EndGrowth

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Embedding
end SteklovLean.Realization.Embedding

@[expose] public section

/-! # The surfaces of the three families

`minimalHeight` lists the properties of the height in thm:existence. For every member of a family and every such height,
the graph is a surface of the main theorem with the type of the member, its ends are regular with the growths of the pregluing, and outside
a compact set it is the union of the graphs of its ends. The premise is the conclusion of thm:existence;
the regularity `reg:smoothness` is `elliptic_regularity`. -/

noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Topology Filter Metric Function
open scoped ContDiff NNReal
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.ForceBallField
  SteklovLean.Realization.Embedding SteklovLean.Realization.Flux SteklovLean.Realization.Flux.EndDecay

local notation "E3" => ExteriorAmbient
local notation "Plane" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient

/-- **The height of thm:existence**: `w` is of class `C²` on `M` with `|w| ≤ μ`, the gradient bound
`μ/R` and the Neumann condition, it converges on every end `φ i` in the weighted `C^{2,α}` norm, and its graph is minimal. -/
structure minimalHeight (M : Set E3) (R : E3 → ℝ) {ι : Type} (φ : ι → Plane → E3) (α' δ' μ : ℝ) (ν : E3 → E3)
    (β : Phase × ℝ → Phase) (w : E3 → ℝ) : Prop where
  height : heightOn M R μ w
  ends : ∀ i, ∃ w₀ B T, endHeight α' δ' B T w₀ fun x => w (φ i x)
  normal : unitNormalOn M ν
  flow : ∃ (η : ℝ) (V : Set Phase), auxiliaryFlow η V β ∧ ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η) ∧ normalPhases M V ∧ μ < η/2
  minimal : sourceEq M β ν R w fun _ => 0


end SteklovLean.Realization.Assembly
