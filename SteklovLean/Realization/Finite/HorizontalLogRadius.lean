module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Realization.Finite.PhysicalRadiusFirstOrder

@[expose] public section

/-! The logarithm of the flat radius under the actual inverse chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set
namespace SteklovLean.Realization.Finite

/-- The Euclidean length of a product-coordinate displacement is Lipschitz. -/
theorem physicalRadiusFlatDisplacement_sub_le (u v : ℝ × ℝ) :
    |physicalRadiusFlatDisplacement u - physicalRadiusFlatDisplacement v| ≤
      2 * ‖u-v‖ := by
  let f : ℝ × ℝ → ℂ := fun x => ⟨x.1,x.2⟩
  have he (x : ℝ × ℝ) : ‖f x‖ = physicalRadiusFlatDisplacement x := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [f, physicalRadiusFlatDisplacement, pow_two]
  have hsub : f u - f v = f (u-v) := by
    apply Complex.ext <;> rfl
  calc
    _ = |‖f u‖ - ‖f v‖| := by rw [he,he]
    _ ≤ ‖f u - f v‖ := abs_norm_sub_norm_le _ _
    _ = physicalRadiusFlatDisplacement (u-v) := by rw [hsub,he]
    _ ≤ _ := (physicalRadiusFlatDisplacement_norm_bounds _).2


end SteklovLean.Realization.Finite


