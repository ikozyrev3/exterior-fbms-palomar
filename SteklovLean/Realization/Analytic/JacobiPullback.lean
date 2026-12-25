module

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
public import SteklovLean.Realization.Analytic.ChartJacobi

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite
end SteklovLean.Realization.Finite

@[expose] public section

/-! **The conjugated Jacobi operator does not depend on the coordinates.** `pullJet P u` is the jet of order two of `u ∘ ψ` when `P` holds the derivatives of the change of coordinates `ψ`; the operator of the chart
`Y ∘ ψ` on the jet of `u ∘ ψ` is the operator of `Y` on the jet of `u` (`conjJacobi_pull`, `conjJacobi_comp`). This identifies the operators on the necks and sheets for different forces after the changes of variables. -/
noncomputable section
open scoped Topology ContDiff
namespace Steklov.Realization.Analytic.Jets
open Set Filter
open SteklovLean.Realization.Finite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- The derivatives of order one and two of a map `ψ` of the plane at a point: `ψ_v = (p1, p2)`, `ψ_φ = (q1, q2)`, `ψ_vv = (r1, r2)`, `ψ_vφ = (s1, s2)`, `ψ_φφ = (t1, t2)`. -/
structure PlaneJet where
  (p1 p2 q1 q2 r1 r2 s1 s2 t1 t2 : ℝ)

namespace PlaneJet
variable (P : PlaneJet)

/-- The Jacobian. -/
def det : ℝ := P.p1 * P.q2 - P.p2 * P.q1

/-- The chain rule for the derivatives of order one and two. -/
def pull1 (u : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![P.p1 * u 0 + P.p2 * u 1, P.q1 * u 0 + P.q2 * u 1,
    P.p1 ^ 2 * u 2 + 2 * (P.p1 * P.p2 * u 3) + P.p2 ^ 2 * u 4 + (P.r1 * u 0 + P.r2 * u 1),
    P.p1 * P.q1 * u 2 + (P.p1 * P.q2 + P.p2 * P.q1) * u 3 + P.p2 * P.q2 * u 4 + (P.s1 * u 0 + P.s2 * u 1),
    P.q1 ^ 2 * u 2 + 2 * (P.q1 * P.q2 * u 3) + P.q2 ^ 2 * u 4 + (P.t1 * u 0 + P.t2 * u 1)]

/-- The jet of `u ∘ ψ`. -/
def pullJet (u : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![u 0, P.p1 * u 1 + P.p2 * u 2, P.q1 * u 1 + P.q2 * u 2,
    P.p1 ^ 2 * u 3 + 2 * (P.p1 * P.p2 * u 4) + P.p2 ^ 2 * u 5 + (P.r1 * u 1 + P.r2 * u 2),
    P.p1 * P.q1 * u 3 + (P.p1 * P.q2 + P.p2 * P.q1) * u 4 + P.p2 * P.q2 * u 5 + (P.s1 * u 1 + P.s2 * u 2),
    P.q1 ^ 2 * u 3 + 2 * (P.q1 * P.q2 * u 4) + P.q2 ^ 2 * u 5 + (P.t1 * u 1 + P.t2 * u 2)]

/-- The second order part, which acts on tensors. -/
def quad (h : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![0, 0, P.p1 ^ 2 * h 2 + 2 * (P.p1 * P.p2 * h 3) + P.p2 ^ 2 * h 4, P.p1 * P.q1 * h 2 + (P.p1 * P.q2 + P.p2 * P.q1) * h 3 + P.p2 * P.q2 * h 4,
    P.q1 ^ 2 * h 2 + 2 * (P.q1 * P.q2 * h 3) + P.q2 ^ 2 * h 4]
end PlaneJet

/-- The entries of the chart `Y ∘ ψ` with the factor `Ω ∘ ψ`. -/
def pullEntries (P : PlaneJet) (a : Entry → ℝ) : Entry → ℝ := Sum.elim (fun i => P.pull1 (fun j => a (.inl (i.1, j))) i.2) (P.pullJet fun j => a (.inr j))

section Algebra
variable (P : PlaneJet) (a : Entry → ℝ)

theorem pullJet_prod (q u : Fin 6 → ℝ) : prodJet (P.pullJet q) (P.pullJet u) = P.pullJet (prodJet q u) := by
  funext m
  fin_cases m <;> simp [prodJet, PlaneJet.pullJet, PlaneJet.pull1] <;> ring

theorem pullEntries_recip : recip (pullEntries P a) = P.pullJet (recip a) := by
  funext m
  fin_cases m <;> simp [recip, pullEntries, PlaneJet.pullJet, PlaneJet.pull1] <;> ring

theorem pull_dot0 (i : Fin 5) : dot (pullEntries P a) i 0 = P.p1 * P.pull1 (fun j => dot a j 0) i + P.p2 * P.pull1 (fun j => dot a j 1) i := by
  fin_cases i <;> simp [dot, pullEntries, PlaneJet.pull1] <;> ring

theorem pull_dot1 (i : Fin 5) : dot (pullEntries P a) i 1 = P.q1 * P.pull1 (fun j => dot a j 0) i + P.q2 * P.pull1 (fun j => dot a j 1) i := by
  fin_cases i <;> simp [dot, pullEntries, PlaneJet.pull1] <;> ring

theorem dot_comm (i j : Fin 5) : dot a i j = dot a j i := by simp only [dot]; ring

theorem pull_gdet : gdet (pullEntries P a) = P.det ^ 2 * gdet a := by
  simp only [gdet, dot, pullEntries, PlaneJet.pull1, PlaneJet.det, Sum.elim_inl, Matrix.cons_val]; ring

theorem pull_trip (i : Fin 5) (hi : 2 ≤ i) : trip (pullEntries P a) i = P.det * P.quad (trip a) i := by
  fin_cases i <;> first | (exact absurd hi (by decide)) | (simp [trip, pullEntries, PlaneJet.pull1, PlaneJet.quad, PlaneJet.det]; ring)

variable {P a} (hD : P.det ≠ 0)
include hD

/-- The inverse metric is a tensor. -/
theorem pull_inv : i11 a = P.p1 ^ 2 * i11 (pullEntries P a) + 2 * (P.p1 * P.q1 * i12 (pullEntries P a)) + P.q1 ^ 2 * i22 (pullEntries P a) ∧
    i12 a = P.p1 * P.p2 * i11 (pullEntries P a) + (P.p1 * P.q2 + P.p2 * P.q1) * i12 (pullEntries P a) + P.q1 * P.q2 * i22 (pullEntries P a) ∧
    i22 a = P.p2 ^ 2 * i11 (pullEntries P a) + 2 * (P.p2 * P.q2 * i12 (pullEntries P a)) + P.q2 ^ 2 * i22 (pullEntries P a) := by
  have k : P.det ^ 2 * (P.det ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hD)
  have e00 : dot (pullEntries P a) 0 0 = P.p1 ^ 2 * dot a 0 0 + 2 * (P.p1 * P.p2 * dot a 0 1) + P.p2 ^ 2 * dot a 1 1 := by simp [dot, pullEntries, PlaneJet.pull1]; ring
  have e01 : dot (pullEntries P a) 0 1 = P.p1 * P.q1 * dot a 0 0 + (P.p1 * P.q2 + P.p2 * P.q1) * dot a 0 1 + P.p2 * P.q2 * dot a 1 1 := by simp [dot, pullEntries, PlaneJet.pull1]; ring
  have e11 : dot (pullEntries P a) 1 1 = P.q1 ^ 2 * dot a 0 0 + 2 * (P.q1 * P.q2 * dot a 0 1) + P.q2 ^ 2 * dot a 1 1 := by simp [dot, pullEntries, PlaneJet.pull1]; ring
  simp only [i11, i12, i22, pull_gdet, mul_inv, e00, e01, e11]
  generalize (P.det ^ 2)⁻¹ = x at k ⊢
  simp only [PlaneJet.det] at k
  exact ⟨by linear_combination (-(dot a 1 1 * (gdet a)⁻¹)) * k, by linear_combination (dot a 0 1 * (gdet a)⁻¹) * k, by linear_combination (-(dot a 0 0 * (gdet a)⁻¹)) * k⟩

variable (hg : gdet a ≠ 0)
include hg


/-- The Christoffel symbols in the new coordinates, `i = 2, 3, 4`. -/
theorem pull_chr (i : Fin 5) : P.p1 * chr1 (pullEntries P a) i + P.q1 * chr2 (pullEntries P a) i = P.pull1 (chr1 a) i ∧
    P.p2 * chr1 (pullEntries P a) i + P.q2 * chr2 (pullEntries P a) i = P.pull1 (chr2 a) i := by
  obtain ⟨e1, e2, e3⟩ := pull_inv (a := a) hD
  have x1 : P.p1 * chr1 (pullEntries P a) i + P.q1 * chr2 (pullEntries P a) i = i11 a * P.pull1 (fun j => dot a j 0) i + i12 a * P.pull1 (fun j => dot a j 1) i := by
    simp only [chr1, chr2, pull_dot0, pull_dot1, e1, e2]; ring
  have x2 : P.p2 * chr1 (pullEntries P a) i + P.q2 * chr2 (pullEntries P a) i = i12 a * P.pull1 (fun j => dot a j 0) i + i22 a * P.pull1 (fun j => dot a j 1) i := by
    simp only [chr1, chr2, pull_dot0, pull_dot1, e2, e3]; ring
  rw [x1, x2]
  constructor <;> fin_cases i <;> simp [PlaneJet.pull1, chr1, chr2] <;> ring

omit hg in
theorem pull_sff : ∃ ε : ℝ, ε * ε = 1 ∧ ∀ i : Fin 5, 2 ≤ i → sff (pullEntries P a) i = ε * P.quad (sff a) i := by
  refine ⟨P.det * |P.det|⁻¹, ?_, fun i hi => ?_⟩
  · have : |P.det| ≠ 0 := abs_ne_zero.mpr hD
    field_simp
    exact (sq_abs _).symm
  · rw [sff, pull_trip P a i hi, pull_gdet, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, mul_inv]
    fin_cases i <;> first | (exact absurd hi (by decide)) | (simp [PlaneJet.quad, sff]; ring)

omit hg in
theorem pull_normA : normA (pullEntries P a) = normA a := by
  obtain ⟨ε, he, h⟩ := pull_sff (a := a) hD
  obtain ⟨e1, e2, e3⟩ := pull_inv (a := a) hD
  simp only [normA, h 2 (by decide), h 3 (by decide), h 4 (by decide), e1, e2, e3, PlaneJet.quad, Matrix.cons_val]
  generalize i11 (pullEntries P a) = x, i12 (pullEntries P a) = y, i22 (pullEntries P a) = z, sff a 2 = l, sff a 3 = m, sff a 4 = n
  trans ε * ε * (((x * (P.p1 ^ 2 * l + 2 * (P.p1 * P.p2 * m) + P.p2 ^ 2 * n) + y * (P.p1 * P.q1 * l + (P.p1 * P.q2 + P.p2 * P.q1) * m + P.p2 * P.q2 * n)) ^ 2) +
    2 * ((x * (P.p1 * P.q1 * l + (P.p1 * P.q2 + P.p2 * P.q1) * m + P.p2 * P.q2 * n) + y * (P.q1 ^ 2 * l + 2 * (P.q1 * P.q2 * m) + P.q2 ^ 2 * n)) *
      (y * (P.p1 ^ 2 * l + 2 * (P.p1 * P.p2 * m) + P.p2 ^ 2 * n) + z * (P.p1 * P.q1 * l + (P.p1 * P.q2 + P.p2 * P.q1) * m + P.p2 * P.q2 * n))) +
    (y * (P.p1 * P.q1 * l + (P.p1 * P.q2 + P.p2 * P.q1) * m + P.p2 * P.q2 * n) + z * (P.q1 ^ 2 * l + 2 * (P.q1 * P.q2 * m) + P.q2 ^ 2 * n)) ^ 2)
  · ring
  · rw [he]; ring

/-- **The Jacobi operator in the new coordinates.** -/
theorem pull_jacobi (w : Fin 6 → ℝ) : jacobi (pullEntries P a) (P.pullJet w) = jacobi a w := by
  have c (i : Fin 5) : chr1 (pullEntries P a) i * P.pullJet w 1 + chr2 (pullEntries P a) i * P.pullJet w 2 = P.pull1 (chr1 a) i * w 1 + P.pull1 (chr2 a) i * w 2 := by
    obtain ⟨h1, h2⟩ := pull_chr hD hg i
    rw [← h1, ← h2]
    simp [PlaneJet.pullJet, PlaneJet.pull1]; ring
  obtain ⟨e1, e2, e3⟩ := pull_inv (a := a) hD
  have base : chr1 a 0 = 1 ∧ chr2 a 0 = 0 ∧ chr1 a 1 = 0 ∧ chr2 a 1 = 1 := by
    have k : gdet a * (gdet a)⁻¹ = 1 := mul_inv_cancel₀ hg
    simp only [chr1, chr2, i11, i12, i22]
    generalize (gdet a)⁻¹ = x at k ⊢
    simp only [gdet] at k
    rw [dot_comm a 1 0]
    exact ⟨by linear_combination k, by ring, by ring, by linear_combination k⟩
  obtain ⟨b1, b2, b3, b4⟩ := base
  have s : jacobi (pullEntries P a) (P.pullJet w) = i11 (pullEntries P a) * (P.pullJet w 3 - (chr1 (pullEntries P a) 2 * P.pullJet w 1 + chr2 (pullEntries P a) 2 * P.pullJet w 2)) +
      2 * (i12 (pullEntries P a) * (P.pullJet w 4 - (chr1 (pullEntries P a) 3 * P.pullJet w 1 + chr2 (pullEntries P a) 3 * P.pullJet w 2))) +
      i22 (pullEntries P a) * (P.pullJet w 5 - (chr1 (pullEntries P a) 4 * P.pullJet w 1 + chr2 (pullEntries P a) 4 * P.pullJet w 2)) + normA (pullEntries P a) * w 0 := by
    simp only [jacobi, show P.pullJet w 0 = w 0 from rfl]; ring
  rw [s, c, c, c, pull_normA hD]
  simp only [jacobi, e1, e2, e3]
  simp [PlaneJet.pullJet, PlaneJet.pull1, b1, b2, b3, b4]
  ring

/-- **The conjugated Jacobi operator does not depend on the coordinates** (algebraic form). -/
theorem conjJacobi_pull (u : Fin 6 → ℝ) : conjJacobi (pullEntries P a) (P.pullJet u) = conjJacobi a u := by
  rw [conjJacobi, pullEntries_recip, pullJet_prod, pull_jacobi hD hg]; rfl
end Algebra


end Steklov.Realization.Analytic.Jets
