module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

/-!
# Global representatives of local smooth scalar and tangent germs

A smooth bump supported inside a chart patch turns locally C2 scalar
coefficients into global C2 functions with the same germ. The existing
vector-bundle extension theorem does the same for tangent fields.
-/

noncomputable section
open Bundle Manifold Filter Module
open scoped ContDiff Manifold Topology

namespace SteklovLean.ImmersionLocalSmoothGerm

set_option linter.unusedSectionVars false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]

/-- Every local C2 scalar germ on an open manifold patch has a global C2
representative agreeing near the chosen point. -/
theorem exists_global_scalar_germ
    {u : Set M} (hu : IsOpen u) {f : M → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 2 f u) {p : M} (hp : p ∈ u) :
    ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) 2 g ∧ f =ᶠ[𝓝 p] g := by
  have huN : u ∈ 𝓝 p := hu.mem_nhds hp
  obtain ⟨φ, hφsub, _⟩ :=
    (SmoothBumpFunction.nhds_basis_support (I := I) huN).mem_iff.mp huN
  refine ⟨(φ : M → ℝ) * f, ?_, ?_⟩
  · apply contMDiff_of_tsupport
    intro q hq
    have hqU : q ∈ u := hφsub (tsupport_mul_subset_left hq)
    have hprod : ContMDiffOn I 𝓘(ℝ, ℝ) 2 ((φ : M → ℝ) * f) u :=
      (φ.contMDiff.of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)).contMDiffOn.mul hf
    exact hprod.contMDiffAt (hu.mem_nhds hqU)
  · filter_upwards [φ.eventuallyEq_one] with q hφq
    have hφq' : (φ : M → ℝ) q = 1 := by simpa using hφq
    simp [hφq']

/-- Every local C2 tangent-field germ has a global C2 representative. -/
theorem exists_global_tangent_germ
    {u : Set M} (hu : IsOpen u)
    {X : ∀ p : M, TangentSpace I p}
    (hX : ContMDiffOn I (I.prod 𝓘(ℝ, E)) 2 (T% X) u)
    {p : M} (hp : p ∈ u) :
    ∃ X' : ∀ p : M, TangentSpace I p,
      ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X') ∧ X =ᶠ[𝓝 p] X' := by
  have huN : u ∈ 𝓝 p := hu.mem_nhds hp
  obtain ⟨φ, hφsub, _⟩ :=
    (SmoothBumpFunction.nhds_basis_support (I := I) huN).mem_iff.mp huN
  refine ⟨(φ : M → ℝ) • X, ?_, ?_⟩
  · exact ContMDiffOn.smul_section_of_tsupport
      ((φ.contMDiff.of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)).contMDiffOn)
      hu hφsub hX
  · filter_upwards [φ.eventuallyEq_one] with q hφq
    have hφq' : (φ : M → ℝ) q = 1 := by simpa using hφq
    change X q = φ q • X q
    rw [hφq', one_smul]

/-- Every point of a smooth two-dimensional source admits a pair of
*global* C2 tangent sections whose values form the chosen local-frame
basis at that point. The sections are constructed by bump-cutting the
actual tangent-bundle trivialization, not assumed as geometric input. -/
theorem exists_global_tangent_frame_at
    (p : M) (b : Basis (Fin 2) ℝ E) :
    ∃ X : Fin 2 → (∀ q : M, TangentSpace I q),
      (∀ i, ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% (X i))) ∧
      (∀ i, (trivializationAt E (TangentSpace I) p).localFrame b i =ᶠ[𝓝 p] X i) ∧
      LinearIndependent ℝ (fun i => X i p) := by
  classical
  let t := trivializationAt E (TangentSpace I) p
  have hp : p ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) p
  have hlocal (i : Fin 2) :
      ContMDiffOn I (I.prod 𝓘(ℝ, E)) 2 (T% (t.localFrame b i)) t.baseSet :=
    t.contMDiffOn_localFrame_baseSet (n := 2) b i
  have hglobal (i : Fin 2) :
      ∃ X : ∀ q : M, TangentSpace I q,
        ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X) ∧
        t.localFrame b i =ᶠ[𝓝 p] X :=
    exists_global_tangent_germ t.open_baseSet (hlocal i) hp
  choose X hX hXe using hglobal
  refine ⟨X, hX, hXe, ?_⟩
  have heq (i : Fin 2) : X i p = t.basisAt b hp i := by
    rw [← (hXe i).self_of_nhds]
    exact t.localFrame_apply_of_mem_baseSet b hp
  have heqfun : (fun i : Fin 2 => X i p) = t.basisAt b hp := by
    funext i
    exact heq i
  rw [heqfun]
  exact (t.basisAt b hp).linearIndependent

/-- Each coefficient of a global C2 tangent field in the actual
local tangent-bundle frame has a global C2 scalar representative with
the same germ at the chart point. -/
theorem exists_global_localFrameCoeff_germ
    (p : M) (b : Basis (Fin 2) ℝ E)
    (U : ∀ q : M, TangentSpace I q)
    (hU : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% U))
    (i : Fin 2) :
    ∃ a : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) 2 a ∧
      (fun q => (trivializationAt E (TangentSpace I) p).localFrameCoeff I b i q (U q))
        =ᶠ[𝓝 p] a := by
  let t := trivializationAt E (TangentSpace I) p
  have hp : p ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) p
  have hcoeff : ContMDiffOn I 𝓘(ℝ, ℝ) 2
      (fun q => t.localFrameCoeff I b i q (U q)) t.baseSet := by
    exact contMDiffOn_baseSet_localFrameCoeff (e := t) b hU.contMDiffOn i
  exact exists_global_scalar_germ t.open_baseSet hcoeff hp

end SteklovLean.ImmersionLocalSmoothGerm


