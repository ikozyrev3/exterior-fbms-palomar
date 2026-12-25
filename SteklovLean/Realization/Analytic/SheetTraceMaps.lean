module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Sym.Card
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Analytic.SheetOperatorRelation

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic.Collar
end Steklov.Realization.Analytic.Collar
namespace Steklov.Realization.Analytic.Jets
end Steklov.Realization.Analytic.Jets
namespace SteklovLean.Realization.Finite.AnnulusGraph
end SteklovLean.Realization.Finite.AnnulusGraph
namespace SteklovLean.Realization.Finite.BridgeScale
end SteklovLean.Realization.Finite.BridgeScale
namespace SteklovLean.Realization.Finite.StackOuter
end SteklovLean.Realization.Finite.StackOuter

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **prop:operator, the traces of the sheet heights as operators.** `SheetHeightData.exists_trace_maps`: the value traces and the derivative traces `-R ∂_r u` of the heights of a sheet are linear
operators on the height space of def:broken, of norms at most `1` and `3`. With `CollarPiece.exists_trace_map` they give the perturbation of the derivative traces at a half cut of the stacking
as a bounded linear map on that space (`CollarPiece.exists_height_trace_map`). -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Jets Collar SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.StackOuter
open SteklovLean.Realization.Finite.BridgeScale
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
local instance localInstance_9bac92dd_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The component of a family of traces at a half cut. -/
def halfValueAt {κF κH : Type} [Fintype κF] [Fintype κH] {α : ℝ≥0} (j : κH) : (∀ i, MixV κF κH α i) →ₗ[ℝ] HalfNeumannC2Jet α := LinearMap.proj (φ := fun i => MixV κF κH α i) (.inr j)
def halfDerivativeAt {κF κH : Type} [Fintype κF] [Fintype κH] {α : ℝ≥0} (j : κH) : (∀ i, MixT κF κH α i) →ₗ[ℝ] HalfNeumannC1Jet α := LinearMap.proj (φ := fun i => MixT κF κH α i) (.inr j)
theorem norm_halfValueAt_le {κF κH : Type} [Fintype κF] [Fintype κH] {α : ℝ≥0} (j : κH) (Y : ∀ i, MixV κF κH α i) : ‖(halfValueAt j Y).val‖ ≤ ‖Y‖ := norm_le_pi_norm Y (.inr j)
theorem norm_halfDerivativeAt_le {κF κH : Type} [Fintype κF] [Fintype κH] {α : ℝ≥0} (j : κH) (W : ∀ i, MixT κF κH α i) : ‖(halfDerivativeAt j W).val‖ ≤ ‖W‖ := norm_le_pi_norm W (.inr j)

namespace SheetHeightData
variable (H : SheetHeightData)

/-- **The trace operators of a sheet.** -/
theorem exists_trace_maps (hα : 0 < (H.α : ℝ)) (hα1 : (H.α : ℝ) ≤ 1) {K : ℝ} (hfar : ∀ j, filledDoublingA H.T.d + 1 ≤ (H.T.tF j).val)
    (hr : SheetHeightRadii (sheetTau H.T.tF) (mixAngle H.T.θF H.T.θH) (sheetHole H.R H.T.tF) H.T.κ K) :
    ∃ (P : H.Space →ₗ[ℝ] ∀ j, MixV (Fin H.T.γ) (Fin H.T.β) H.α j) (Q : H.Space →ₗ[ℝ] ∀ j, MixT (Fin H.T.γ) (Fin H.T.β) H.α j),
      ∀ u, H.T.HasTraces H.R (H.toFun u) (P u) (Q u) ∧ ‖P u‖ ≤ ‖u‖ ∧ ‖Q u‖ ≤ 3 * ‖u‖ := by
  have ex (u : H.Space) (M : ℝ) (hM : ‖u‖ < M) : ∃ (Y : ∀ j, MixV (Fin H.T.γ) (Fin H.T.β) H.α j) (W : ∀ j, MixT (Fin H.T.γ) (Fin H.T.β) H.α j),
      H.T.HasTraces H.R (H.toFun u) Y W ∧ ‖Y‖ ≤ M ∧ ‖W‖ ≤ 3 * M :=
    ReferenceSheet.exists_traces_of_height hα hα1 H.pos ((norm_nonneg u).trans hM.le) hfar hr (H.isHeight u).regular (H.isHeight u).neumann (H.bound_of_lt hM)
  choose Y W h using fun u => ex u (‖u‖ + 1) (lt_add_one _)
  have co (c : ℝ) (u v : H.Space) : Y (c • u + v) = c • Y u + Y v ∧ W (c • u + v) = c • W u + W v := by
    have e : H.toFun (c • u + v) = fun p => c * H.toFun u p + H.toFun v p := by rw [map_add, map_smul]; rfl
    have h1 := (h u).1.combination hfar hr c (h v).1 (H.isHeight u).regular (H.isHeight v).regular
    rw [← e] at h1
    exact SheetOperatorData.mixTraces_unique (h (c • u + v)).1 h1
  have z : Y 0 = 0 ∧ W 0 = 0 := by
    have h1 := co 1 0 0
    simp only [one_smul, add_zero] at h1
    exact ⟨left_eq_add.mp h1.1, left_eq_add.mp h1.2⟩
  refine ⟨⟨⟨Y, fun u v => ?_⟩, fun c u => ?_⟩, ⟨⟨W, fun u v => ?_⟩, fun c u => ?_⟩, fun u => ⟨(h u).1, ?_, ?_⟩⟩
  · simpa only [one_smul] using (co 1 u v).1
  · simpa only [add_zero, z.1, RingHom.id_apply] using (co c u 0).1
  · simpa only [one_smul] using (co 1 u v).2
  · simpa only [add_zero, z.2, RingHom.id_apply] using (co c u 0).2
  · refine le_of_forall_gt_imp_ge_of_dense fun M hM => ?_
    obtain ⟨Y', W', h1, h2, -⟩ := ex u M hM
    exact (congrArg norm (SheetOperatorData.mixTraces_unique (h u).1 h1).1).trans_le h2
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨Y', W', h1, -, h2⟩ := ex u (‖u‖ + ε / 3) (by linarith)
    exact (congrArg norm (SheetOperatorData.mixTraces_unique (h u).1 h1).2).trans_le (h2.trans (by linarith))

/-- The traces at one half cut, in the spaces of the half cut. -/
theorem exists_half_trace_maps (hα : 0 < (H.α : ℝ)) (hα1 : (H.α : ℝ) ≤ 1) {K : ℝ} (hfar : ∀ j, filledDoublingA H.T.d + 1 ≤ (H.T.tF j).val)
    (hr : SheetHeightRadii (sheetTau H.T.tF) (mixAngle H.T.θF H.T.θH) (sheetHole H.R H.T.tF) H.T.κ K) (j : Fin H.T.β) :
    ∃ (P : H.Space →ₗ[ℝ] HalfNeumannC2Jet H.α) (Q : H.Space →ₗ[ℝ] HalfNeumannC1Jet H.α), (∀ v, ‖(P v).val‖ ≤ 3 * ‖v‖) ∧ (∀ v, ‖(Q v).val‖ ≤ 3 * ‖v‖) ∧
      ∀ v Y W, H.T.HasTraces H.R (H.toFun v) Y W → halfValueAt j Y = P v ∧ halfDerivativeAt j W = Q v :=
  (H.exists_trace_maps hα hα1 hfar hr).elim fun P h' => h'.elim fun Q h => ⟨(halfValueAt j).comp P, (halfDerivativeAt j).comp Q,
    fun v => (norm_halfValueAt_le j (P v)).trans ((h v).2.1.trans (by linarith [norm_nonneg v])), fun v => (norm_halfDerivativeAt_le j (Q v)).trans (h v).2.2,
    fun _ _ _ hv => ⟨congrArg (halfValueAt j) (SheetOperatorData.mixTraces_unique hv (h _).1).1, congrArg (halfDerivativeAt j) (SheetOperatorData.mixTraces_unique hv (h _).1).2⟩⟩
end SheetHeightData

/-- `N` is the function `(a₁ W - a₂ ∂_φ Y) - (b₁ W - b₂ ∂_φ Y)` on the open half cut. -/
def IsTraceDifference {α : ℝ≥0} (a₁ a₂ b₁ b₂ : ℝ → ℝ) (Y : HalfNeumannC2Jet α) (W N : HalfNeumannC1Jet α) : Prop :=
  ∀ x : NeckHalfAngle, |x.val| < Real.pi / 2 → N.val.val.1 x = (a₁ x.val * W.val.val.1 x - a₂ x.val * Y.val.val.2.1 x) - (b₁ x.val * W.val.val.1 x - b₂ x.val * Y.val.val.2.1 x)

theorem IsTraceDifference.of_eq {α : ℝ≥0} {a₁ a₂ b₁ b₂ : ℝ → ℝ} {Y Y' : HalfNeumannC2Jet α} {W W' N : HalfNeumannC1Jet α} (h : IsTraceDifference a₁ a₂ b₁ b₂ Y W N) (e : Y' = Y) (e' : W' = W) :
    IsTraceDifference a₁ a₂ b₁ b₂ Y' W' N := by
  subst e e'
  exact h


end Steklov.Realization.Analytic
