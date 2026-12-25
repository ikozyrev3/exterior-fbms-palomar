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
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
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
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

@[expose] public section

noncomputable section
open Set
namespace SteklovLean.Realization.Finite

/-- Gap-adapted representatives of the ORIGINAL circle points. Centres to
the right of the chosen gap are shifted by one full period. -/
def stackingGapLift {I : Type*} (v : I → ℝ) (a : ℝ) (j : I) : ℝ :=
  if v j ≤ a then v j else v j-2*Real.pi

theorem stackingGapLift_coe {I : Type*} (v : I → ℝ) (a : ℝ) (j : I) :
    (stackingGapLift v a j : Real.Angle) = (v j : Real.Angle) := by
  unfold stackingGapLift
  split_ifs
  · rfl
  · simp only [Real.Angle.coe_sub,Real.Angle.coe_two_pi,sub_zero]

/-- An empty ordinary cyclic gap supplies the genuine lifted differences
needed by the phase maximum theorem, directly from geometric order data. -/
theorem stackingGapLift_mem_Ioo {I : Type*} (v : I → ℝ) {a b t : ℝ}
    (hv : ∀ j, v j ∈ Ico 0 (2*Real.pi)) (ha : 0 ≤ a)
    (hb : b < 2*Real.pi) (ht : t ∈ Ioo a b)
    (hgap : ∀ j, v j ≤ a ∨ b ≤ v j) (j : I) :
    t-stackingGapLift v a j ∈ Ioo 0 (2*Real.pi) := by
  have hvj := hv j
  have ht0 : a < t := ht.1
  have ht1 : t < b := ht.2
  have hv0 : 0 ≤ v j := hvj.1
  have hv1 : v j < 2*Real.pi := hvj.2
  unfold stackingGapLift
  by_cases h : v j ≤ a
  · rw [ite_eq_left h]
    constructor <;> linarith
  · rw [ite_eq_right h]
    have hbj : b ≤ v j := (hgap j).resolve_left h
    constructor <;> linarith

/-- Both finite-potential endpoint hypotheses follow from original distinct
centres and an empty gap, with no assumed phase existence or maximum. -/
theorem stackingGapLift_endpoints {I : Type*} (v : I → ℝ) {a b : ℝ}
    (hv : ∀ j, v j ∈ Ico 0 (2*Real.pi)) (hab : a < b)
    (hinj : Function.Injective v) (jl jr : I) (hl : v jl = a) (hr : v jr = b)
    (hgap : ∀ j, v j ≤ a ∨ b ≤ v j) :
    stackingGapLift v a jl = a ∧ b-stackingGapLift v a jr = 2*Real.pi ∧
    (∀ k, k ≠ jl → a-stackingGapLift v a k ∈ Ioo 0 (2*Real.pi)) ∧
    (∀ k, k ≠ jr → b-stackingGapLift v a k ∈ Ioo 0 (2*Real.pi)) := by
  have ha : 0 ≤ a := hl ▸ (hv jl).1
  have hb : b < 2*Real.pi := hr ▸ (hv jr).2
  refine ⟨?_,?_,?_,?_⟩
  · simp [stackingGapLift,hl]
  · have h : ¬v jr ≤ a := by rw [hr]; linarith
    unfold stackingGapLift
    rw [ite_eq_right h,hr]
    ring
  · intro k hk
    have hne : v k ≠ a := fun h => hk (hinj (h.trans hl.symm))
    have h0 : 0 ≤ v k := (hv k).1
    have h1 : v k < 2*Real.pi := (hv k).2
    unfold stackingGapLift
    by_cases h : v k ≤ a
    · rw [ite_eq_left h]
      have hlt : v k < a := lt_of_le_of_ne h hne
      constructor <;> linarith
    · rw [ite_eq_right h]
      have hk1 : b ≤ v k := (hgap k).resolve_left h
      constructor <;> linarith
  · intro k hk
    have hne : v k ≠ b := fun h => hk (hinj (h.trans hr.symm))
    have h0 : 0 ≤ v k := (hv k).1
    have h1 : v k < 2*Real.pi := (hv k).2
    unfold stackingGapLift
    by_cases h : v k ≤ a
    · rw [ite_eq_left h]
      constructor <;> linarith
    · rw [ite_eq_right h]
      have hk1 : b ≤ v k := (hgap k).resolve_left h
      have hlt : b < v k := lt_of_le_of_ne hk1 hne.symm
      constructor <;> linarith

end SteklovLean.Realization.Finite


