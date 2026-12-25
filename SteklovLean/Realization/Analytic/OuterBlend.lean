module

public import Mathlib
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Real.Basic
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
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Topology.Order.Filter
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Finite.ArticlePregluingInterpolation

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite.BridgeScale
end SteklovLean.Realization.Finite.BridgeScale
namespace SteklovLean.Realization.Finite.BridgeTail
end SteklovLean.Realization.Finite.BridgeTail
namespace SteklovLean.Realization.Finite.ForceBallField
end SteklovLean.Realization.Finite.ForceBallField
namespace SteklovLean.Realization.Finite.InitialError
end SteklovLean.Realization.Finite.InitialError

@[expose] public section

/-! **lem:continuity: the attachment of the bridges of the doubling to the outer sheets and the force.** For `3√τ ≤ |x| ≤ 4√τ` the interpolation passes from the plateau to the outer sheet. -/
noncomputable section
open scoped Topology ContDiff
open Set Filter Metric Function
namespace Steklov.Realization.Analytic
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.BridgeTail
open SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem radiusSq_complex (x : ℂ) : articlePregluingRadiusSq (x.re, x.im) = ‖x‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [articlePregluingRadiusSq, sq]

/-- **Beyond `2ρ` the interpolation is locally one function** of the parameters and the point: the tail does not enter, and the outer graph enters only for `|x| > 3ρ`. -/
theorem exists_outer_blend {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {m : WithTop ℕ∞} (hm' : m ≤ ∞) (sign : ℝ) {ρ : ℝ} (hρ : 0 < ρ) {𝔅 𝔊 Z : Q × ℝ × ℝ → ℝ} {q₀ : Q} {x₀ : ℂ}
    (l0 : 2 * ρ < ‖x₀‖) (h𝔅 : ContDiffAt ℝ m 𝔅 (q₀, (x₀.re, x₀.im))) {s : Set (Q × ℝ × ℝ)} (h𝔊 : ContDiffWithinAt ℝ m 𝔊 s (q₀, (x₀.re, x₀.im))) (hZ : ContDiffAt ℝ m Z (q₀, (x₀.re, x₀.im))) :
    ∃ T : Q × ℂ → ℝ, ContDiffWithinAt ℝ m T {y | (y.1, (y.2.re, y.2.im)) ∈ s} (q₀, x₀) ∧ ∀ᶠ y in 𝓝 (q₀, x₀), ∀ t B G o : ℝ × ℝ → ℝ,
      B (y.2.re, y.2.im) = 𝔅 (y.1, (y.2.re, y.2.im)) → G (y.2.re, y.2.im) = 𝔊 (y.1, (y.2.re, y.2.im)) → (3 * ρ < ‖y.2‖ → o (y.2.re, y.2.im) = Z (y.1, (y.2.re, y.2.im))) →
      articlePregluingThreeStageInterpolation ρ t (articlePregluingPlateauGraph sign B G) o (y.2.re, y.2.im) = T y := by
  let xy : Q × ℂ → Q × ℝ × ℝ := fun y => (y.1, (y.2.re, y.2.im))
  have cxy : ContDiffAt ℝ m xy (q₀, x₀) :=
    contDiffAt_fst.prodMk ((Complex.reCLM.contDiff.contDiffAt.comp (q₀, x₀) contDiffAt_snd).prodMk (Complex.imCLM.contDiff.contDiffAt.comp (q₀, x₀) contDiffAt_snd))
  let w : Q × ℂ → ℝ := fun y => articlePregluingRadialWeight (3 * ρ) (4 * ρ) (xy y).2
  have cw : ContDiffAt ℝ m w (q₀, x₀) := ((articlePregluingRadialWeight_contDiff (r₀ := 3 * ρ) (r₁ := 4 * ρ)).of_le hm').contDiffAt.comp (q₀, x₀) (contDiffAt_snd.comp (q₀, x₀) cxy)
  have cB : ContDiffAt ℝ m (fun y => 𝔅 (xy y)) (q₀, x₀) := ContDiffAt.comp (q₀, x₀) (g := 𝔅) (f := xy) h𝔅 cxy
  have cZ : ContDiffAt ℝ m (fun y => Z (xy y)) (q₀, x₀) := ContDiffAt.comp (q₀, x₀) (g := Z) (f := xy) hZ cxy
  have cG : ContDiffWithinAt ℝ m (fun y => 𝔊 (xy y)) {y | xy y ∈ s} (q₀, x₀) := ContDiffWithinAt.comp (q₀, x₀) (g := 𝔊) (f := xy) h𝔊 cxy.contDiffWithinAt fun y hy => hy
  refine ⟨fun y => w y * (𝔅 (xy y) + sign * 𝔊 (xy y)) + (1 - w y) * Z (xy y),
    (cw.contDiffWithinAt.mul (cB.contDiffWithinAt.add (contDiffWithinAt_const.mul cG))).add ((contDiffAt_const.sub cw).mul cZ).contDiffWithinAt, ?_⟩
  filter_upwards [(continuousAt_snd (p := (q₀, x₀))).norm.eventually (lt_mem_nhds l0)] with y h2 t B G o hB hG ho
  have e1 : articlePregluingThreeStageInterpolation ρ t (articlePregluingPlateauGraph sign B G) o (y.2.re, y.2.im) =
      articlePregluingOuterInterpolation ρ (articlePregluingPlateauGraph sign B G) o (y.2.re, y.2.im) := by
    refine articlePregluingGraphBlend_eq_outer hρ.le (show ρ < 2 * ρ by linarith) _ _ _ ?_
    rw [radiusSq_complex]
    exact pow_le_pow_left₀ (by positivity) h2.le 2
  rw [e1]
  change w y * (B (y.2.re, y.2.im) + sign * G (y.2.re, y.2.im)) + (1 - w y) * o (y.2.re, y.2.im) = _
  rw [hB, hG]
  rcases lt_or_ge (3 * ρ) ‖y.2‖ with h | h
  · rw [ho h]
  · have : w y = 1 := by
      refine articlePregluingRadialWeight_eq_one_of_radiusSq_le (by positivity) (show 3 * ρ < 4 * ρ by linarith) _ ?_
      change articlePregluingRadiusSq (y.2.re, y.2.im) ≤ _
      rw [radiusSq_complex]
      exact pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [this]
    ring


end Steklov.Realization.Analytic
