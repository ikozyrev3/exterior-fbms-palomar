module

public import Mathlib
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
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
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Sym.Card
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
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

@[expose] public section

/-! **Tracking the solution of an equation with parameters.** If `w i` solves `H (p i, w i) = x i`, stays in a compact set and in a closed set where the limit equation has a single solution,
then `w i` is given near the limit by one smooth function of `(p i, x i)`. This is used for objects that the construction chooses separately for every force. -/
noncomputable section
open scoped Topology ContDiff
open Set Filter Metric Function
namespace Steklov.Realization.Analytic
set_option autoImplicit false

variable {P W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- The local inverse of a chart with parameters, with its uniqueness. -/
theorem exists_local_solution {H : P × W → W} {p₀ : P} {w₀ : W} {A : W ≃L[ℝ] W} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hH : ContDiffAt ℝ n H (p₀, w₀))
    (hA : HasFDerivAt (fun w => H (p₀, w)) (A : W →L[ℝ] W) w₀) :
    ∃ g : P × W → W, ContDiffAt ℝ n g (p₀, H (p₀, w₀)) ∧ g (p₀, H (p₀, w₀)) = w₀ ∧ ∀ᶠ y : P × W in 𝓝 (p₀, w₀), g (y.1, H y) = y.2 := by
  have n0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  let D := fderiv ℝ H (p₀, w₀)
  have dH : HasFDerivAt H D (p₀, w₀) := (hH.differentiableAt n0).hasFDerivAt
  have eA : D.comp (ContinuousLinearMap.inr ℝ P W) = A := (dH.comp w₀ (hasFDerivAt_prodMk_right p₀ w₀)).unique hA
  let f : P × W → P × W := fun y => (y.1, H y)
  let E : (P × W) ≃L[ℝ] (P × W) := (ContinuousLinearEquiv.refl ℝ P).skewProd A (D.comp (ContinuousLinearMap.inl ℝ P W))
  have hE : (E : P × W →L[ℝ] P × W) = (ContinuousLinearMap.fst ℝ P W).prod D := by
    refine ContinuousLinearMap.ext fun v => Prod.ext rfl ?_
    change A v.2 + D (v.1, 0) = D v
    have e2 : A v.2 = D (0, v.2) := by
      have := congrArg (fun L : W →L[ℝ] W => L v.2) eA
      exact this.symm
    rw [e2, ← map_add]
    simp
  have cf : ContDiffAt ℝ n f (p₀, w₀) := contDiffAt_fst.prodMk hH
  have df : HasFDerivAt f (E : P × W →L[ℝ] P × W) (p₀, w₀) := by rw [hE]; exact hasFDerivAt_fst.prodMk dH
  let g := cf.localInverse df n0
  refine ⟨fun y => (g y).2, (cf.to_localInverse df n0).snd, ?_, ?_⟩
  · exact congrArg Prod.snd (cf.localInverse_apply_image df n0)
  · filter_upwards [(cf.hasStrictFDerivAt' df n0).eventually_left_inverse] with y hy
    exact congrArg Prod.snd hy

/-- **Convergence of the solutions.** -/
theorem solutions_tendsto {X W Y : Type*} [TopologicalSpace X] [TopologicalSpace W] [TopologicalSpace Y] [T2Space Y] {ι : Type*} {l : Filter ι} {H : X × W → Y} {p : ι → X} {w : ι → W} {x : ι → Y}
    {p₀ : X} {w₀ : W} {x₀ : Y} {K : Set W} {C : Set (X × W)} (hK : IsCompact K) (hC : IsClosed C) (hp : Tendsto p l (𝓝 p₀)) (hx : Tendsto x l (𝓝 x₀)) (wK : ∀ᶠ i in l, w i ∈ K)
    (wC : ∀ᶠ i in l, (p i, w i) ∈ C) (sol : ∀ᶠ i in l, H (p i, w i) = x i) (cont : ∀ v, (p₀, v) ∈ C → ContinuousAt H (p₀, v)) (uniq : ∀ v, (p₀, v) ∈ C → H (p₀, v) = x₀ → v = w₀) :
    Tendsto w l (𝓝 w₀) := by
  refine tendsto_iff_ultrafilter _ _ _ |>.mpr fun u hu => ?_
  obtain ⟨v, -, hv⟩ := hK.ultrafilter_le_nhds (u.map w) (by rw [Filter.le_principal_iff]; exact hu wK)
  have tw : Tendsto w u (𝓝 v) := hv
  have t : Tendsto (fun i => (p i, w i)) u (𝓝 (p₀, v)) := (hp.mono_left hu).prodMk_nhds tw
  have mC : (p₀, v) ∈ C := hC.mem_of_tendsto t (hu wC)
  have lim : Tendsto x u (𝓝 (H (p₀, v))) := ((cont v mC).tendsto.comp t).congr' (hu sol)
  rw [← uniq v mC (tendsto_nhds_unique lim (hx.mono_left hu))]
  exact tw

/-- **The solutions are given by one smooth function of the parameter and the right side.** -/
theorem exists_solution_function {ι : Type*} {l : Filter ι} {H : P × W → W} {p : ι → P} {w x : ι → W} {p₀ : P} {w₀ : W} {A : W ≃L[ℝ] W} {n : WithTop ℕ∞} {K : Set W} {C : Set (P × W)}
    (hn : 1 ≤ n) (hH : ContDiffAt ℝ n H (p₀, w₀)) (hA : HasFDerivAt (fun w => H (p₀, w)) (A : W →L[ℝ] W) w₀) (hK : IsCompact K) (hC : IsClosed C) (hp : Tendsto p l (𝓝 p₀))
    (hx : Tendsto x l (𝓝 (H (p₀, w₀)))) (wK : ∀ᶠ i in l, w i ∈ K) (wC : ∀ᶠ i in l, (p i, w i) ∈ C) (sol : ∀ᶠ i in l, H (p i, w i) = x i) (cont : ∀ v, (p₀, v) ∈ C → ContinuousAt H (p₀, v))
    (uniq : ∀ v, (p₀, v) ∈ C → H (p₀, v) = H (p₀, w₀) → v = w₀) :
    Tendsto w l (𝓝 w₀) ∧ ∃ g : P × W → W, ContDiffAt ℝ n g (p₀, H (p₀, w₀)) ∧ g (p₀, H (p₀, w₀)) = w₀ ∧ ∀ᶠ i in l, w i = g (p i, x i) := by
  have t := solutions_tendsto hK hC hp hx wK wC sol cont uniq
  obtain ⟨g, cg, eg, near⟩ := exists_local_solution hn hH hA
  refine ⟨t, g, cg, eg, ?_⟩
  filter_upwards [(hp.prodMk_nhds t).eventually near, sol] with i h1 h2
  rw [← h2]
  exact h1.symm


end Steklov.Realization.Analytic
