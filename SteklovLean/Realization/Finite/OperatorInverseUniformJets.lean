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

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- A common coercive lower bound and an upper operator norm bound give a
compact family in finite dimension. No inverse is included in the data. -/
theorem coercive_operator_family_isCompact
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (M B : ℝ) :
    IsCompact {A : E →L[ℝ] F | ‖A‖ ≤ M ∧ ∀ v, ‖v‖ ≤ B * ‖A v‖} := by
  have hc : IsClosed {A : E →L[ℝ] F | ∀ v, ‖v‖ ≤ B * ‖A v‖} := by
    simp only [ofPred_forall]
    apply isClosed_iInter
    intro v
    exact isClosed_le continuous_const
      (continuous_const.mul ((ContinuousLinearMap.apply ℝ F v).continuous.norm))
  exact (isCompact_closedBall (0 : E →L[ℝ] F) M).of_isClosed_subset
    ((isClosed_le continuous_norm continuous_const).inter hc)
    (fun A hA => by simpa only [Metric.mem_closedBall, dist_zero_right] using hA.1)

/-- In equal finite dimensions a coercive lower bound certifies an actual
continuous linear equivalence, and hence smoothness of operator inversion. -/
theorem operator_inverse_contDiffAt_of_lower_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (A : E →L[ℝ] F) (B : ℝ) (hB : ∀ v, ‖v‖ ≤ B * ‖A v‖) :
    ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (E →L[ℝ] F) → (F →L[ℝ] E)) A := by
  have hi : Function.Injective A := by
    apply (LinearMap.ker_eq_bot).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    change A v = 0 at hv
    have hh := hB v
    rw [hv, norm_zero, mul_zero] at hh
    exact norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
  have hs : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi
  let e : E ≃L[ℝ] F := (LinearEquiv.ofBijective A.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv
  have he : (e : E →L[ℝ] F) = A := by ext v; rfl
  rw [← he]
  exact contDiffAt_map_inverse e

/-- EVERY derivative of genuine operator inversion is uniformly bounded on
any family with common upper and coercive lower bounds. The constants are
chosen from a compact set, without assuming any inverse-jet estimate. -/
theorem operator_inverse_uniform_jets_of_bounds
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) (M B : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : E →L[ℝ] F,
      ‖A‖ ≤ M → (∀ v, ‖v‖ ≤ B * ‖A v‖) →
      ‖iteratedFDeriv ℝ n
        (ContinuousLinearMap.inverse : (E →L[ℝ] F) → (F →L[ℝ] E)) A‖ ≤ C := by
  let K := {A : E →L[ℝ] F | ‖A‖ ≤ M ∧ ∀ v, ‖v‖ ≤ B * ‖A v‖}
  have hK : IsCompact K := coercive_operator_family_isCompact M B
  have hc : ContinuousOn (fun A : E →L[ℝ] F =>
      ‖iteratedFDeriv ℝ n (ContinuousLinearMap.inverse : (E →L[ℝ] F) → (F →L[ℝ] E)) A‖) K := by
    intro A hA
    have hj := (operator_inverse_contDiffAt_of_lower_bound hdim A B hA.2).continuousAt_iteratedFDeriv
      (k := n) (by simp)
    have hn := continuous_norm (E := ContinuousMultilinearMap ℝ
      (fun _ : Fin n => E →L[ℝ] F) (F →L[ℝ] E))
    exact (hn.continuousAt.comp hj).continuousWithinAt
  obtain ⟨C,hC⟩ := hK.bddAbove_image hc
  refine ⟨max C 0+1,by positivity,?_⟩
  intro A hA hB
  exact (hC (mem_image_of_mem _ (show A ∈ K from ⟨hA,hB⟩))).trans
    (by linarith [le_max_left C 0])

/-- The composition jet bound needs only genuine smooth germs at the point;
no global smoothness of a choice-defined inverse family is required. -/
theorem norm_iteratedFDeriv_comp_le_of_contDiffAt
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : F → G} {x : E} (n : ℕ)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g (f x))
    (C D : ℝ)
    (hC : ∀ i, i ≤ n → ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ n.factorial * C * D ^ n := by
  obtain ⟨u,hu,hfu⟩ := hf.contDiffOn (m := (n : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨v,hv,hgv⟩ := hg.contDiffOn (m := (n : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨t,htv,ht,hxt⟩ := mem_nhds_iff.mp hv
  obtain ⟨s,hsu,hs,hxs⟩ := mem_nhds_iff.mp (inter_mem hu (hf.continuousAt.preimage_mem_nhds (ht.mem_nhds hxt)))
  have hfs : ContDiffOn ℝ (n : ℕ∞ω) f s := hfu.mono (fun y hy => (hsu hy).1)
  have hgt : ContDiffOn ℝ (n : ℕ∞ω) g t := hgv.mono htv
  have hmap : MapsTo f s t := fun y hy => (hsu hy).2
  have hb := norm_iteratedFDerivWithin_comp_le hgt hfs (le_refl (n : ℕ∞ω))
    ht.uniqueDiffOn hs.uniqueDiffOn hmap hxs
    (C := C) (D := D)
    (fun i hi => by rw [iteratedFDerivWithin_of_isOpen i ht hxt]; exact hC i hi)
    (fun i hi hin => by rw [iteratedFDerivWithin_of_isOpen i hs hxs]; exact hD i hi hin)
  rwa [iteratedFDerivWithin_of_isOpen n hs hxs] at hb

end SteklovLean.Realization.Finite


