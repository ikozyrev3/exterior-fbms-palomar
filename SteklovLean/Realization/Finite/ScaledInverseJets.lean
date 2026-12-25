module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import SteklovLean.Realization.Finite.ScaledHolderFromJets

@[expose] public section

/-! Physical-scale normalization of true jets. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open Set
open scoped ContDiff
namespace SteklovLean.Realization.Finite.ScaledHolder
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The normalized map has precisely the expected physical jet weights. -/
theorem norm_jet_normalized_dilation
    (s : Set F) (hs : IsOpen s) (g : F → E) {r : ℝ} (hr : 0 < r)
    (j : ℕ) {x : F} (hx : r • x ∈ s) (hg : ContDiffAt ℝ j g (r • x)) :
    ‖iteratedFDeriv ℝ j (fun y => r⁻¹ • g (r • y)) x‖ =
      r⁻¹ * r^j * ‖iteratedFDeriv ℝ j g (r • x)‖ := by
  let t := (fun y : F => r • y) ⁻¹' s
  have ht : IsOpen t := hs.preimage (continuous_const_smul r)
  have hxt : x ∈ t := hx
  have hc : ContDiffAt ℝ j (fun y : F => g (r • y)) x :=
    hg.comp x ((contDiff_const.smul contDiff_id).contDiffAt)
  rw [iteratedFDeriv_const_smul_apply' hc, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr)]
  have hh := norm_iteratedFDerivWithin_dilation s hs.uniqueDiffOn g hr j hx
  rw [iteratedFDerivWithin_of_isOpen j hs hx] at hh
  change ‖iteratedFDerivWithin ℝ j (fun y => g (r • y)) t x‖ = _ at hh
  rw [iteratedFDerivWithin_of_isOpen j ht hxt] at hh
  rw [hh]
  ring

/-- A normalized inverse jet bound gives a physical scaled norm bound.
The extra derivative supplies the Hölder term on the convex patch. -/
theorem scaled_norm_of_normalized_jets
    {s : Set F} (hs : IsOpen s) (hc : Convex ℝ s)
    {g : F → E} {k : ℕ} {a r C : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hr : 0 < r) (hC : 0 ≤ C)
    (hd : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 2*r)
    (hg : ∀ x ∈ s, ContDiffAt ℝ (k+1) g x)
    (hj : ∀ j ≤ k+1, ∀ x ∈ s,
      ‖iteratedFDeriv ℝ j (fun y => r⁻¹ • g (r • y)) (r⁻¹ • x)‖ ≤ C) :
    MemScaledHolder s k a r g ∧
      scaledHolderNorm s k a r g ≤ (((k:ℝ)+1) + (2:ℝ)^(1-a)) * (r*C) := by
  have hg' : ContDiffOn ℝ (k+1) g s := fun x hx => (hg x hx).contDiffWithinAt
  apply scaled_holder_from_jets_uniform hc hs ha ha1 hr (mul_nonneg hr.le hC) hd hg'
  intro j hj' x hx
  have he : r • (r⁻¹ • x) = x := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hh := norm_jet_normalized_dilation s hs g hr j (x := r⁻¹ • x)
    (by rw [he]; exact hx) (by rw [he]; exact (hg x hx).of_le (by exact_mod_cast hj'))
  rw [he] at hh
  have hb := hj j hj' x hx
  rw [hh] at hb
  rw [iteratedFDerivWithin_of_isOpen j hs hx]
  have hb' := mul_le_mul_of_nonneg_left hb hr.le
  have heq : r * (r⁻¹ * r^j * ‖iteratedFDeriv ℝ j g x‖) =
      r^j * ‖iteratedFDeriv ℝ j g x‖ := by
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  rw [heq] at hb'
  exact hb'

end SteklovLean.Realization.Finite.ScaledHolder


