module

public import Mathlib.Algebra.Order.Chebyshev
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
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.Complex.RemovableSingularity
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
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Tactic
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.TietzeExtension

@[expose] public section

/-!
# Families which vanish to second order

A smooth function which vanishes together with its derivative in a direction `v` at a base point is
bounded by `C ‖v‖²`, and its variation in the base point is bounded by `C ‖v‖² ‖u-u'‖`. The constant
is uniform near a compact set.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.InitialError
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency false

/-- A function with zero first jet at `0` is bounded on `[0,1]` by its second derivative. -/
theorem second_order_bound {h h' h'' : ℝ → ℝ} {A : ℝ}
    (d1 : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt h (h' s) s)
    (d2 : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt h' (h'' s) s) (h0 : h 0 = 0) (h0' : h' 0 = 0)
    (b : ∀ s ∈ Icc (0:ℝ) 1, |h'' s| ≤ A) : |h 1| ≤ A := by
  have A0 : 0 ≤ A := (abs_nonneg _).trans (b 0 (by simp))
  have b1 (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : |h' s| ≤ A := by
    have k := norm_image_sub_le_of_norm_deriv_le_segment' (f := h') (f' := h'') (C := A) (a := 0) (b := 1)
      (fun x hx => (d2 x hx).hasDerivWithinAt) (fun x hx => b x (Ico_subset_Icc_self hx)) s hs
    rw [h0',sub_zero,sub_zero,Real.norm_eq_abs] at k
    exact k.trans (mul_le_of_le_one_right A0 hs.2)
  have k := norm_image_sub_le_of_norm_deriv_le_segment' (f := h) (f' := h') (C := A) (a := 0) (b := 1)
    (fun x hx => (d1 x hx).hasDerivWithinAt) (fun x hx => b1 x (Ico_subset_Icc_self hx)) 1 (by simp)
  simpa [h0] using k

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smoothness and bounds of the derivatives persist in a uniform neighbourhood of a compact set. -/
theorem uniform_jets {Φ : E → ℝ} {K : Set E} (hK : IsCompact K) (hΦ : ∀ x ∈ K, ContDiffAt ℝ 3 Φ x) :
    ∃ ε M : ℝ, 0 < ε ∧ 0 ≤ M ∧ ∀ κ ∈ K, ∀ x ∈ ball κ ε, ContDiffAt ℝ 3 Φ x ∧
      ‖fderiv ℝ (fderiv ℝ Φ) x‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) x‖ ≤ M := by
  have c2 (x) (hx : x ∈ K) : ContinuousAt (fderiv ℝ (fderiv ℝ Φ)) x :=
    (((hΦ x hx).fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).continuousAt
  have c3 (x) (hx : x ∈ K) : ContinuousAt (fderiv ℝ (fderiv ℝ (fderiv ℝ Φ))) x :=
    ((((hΦ x hx).fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) (by norm_num)).continuousAt
  obtain ⟨M₂,h2⟩ := hK.exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ Φ))
    fun x hx => (c2 x hx).continuousWithinAt
  obtain ⟨M₃,h3⟩ := hK.exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)))
    fun x hx => (c3 x hx).continuousWithinAt
  let M := max (max M₂ M₃) 0+1
  have m2 : M₂ < M := by have := le_max_left (max M₂ M₃) 0; have := le_max_left M₂ M₃; unfold M; linarith
  have m3 : M₃ < M := by have := le_max_left (max M₂ M₃) 0; have := le_max_right M₂ M₃; unfold M; linarith
  have sub : K ⊆ interior {x | ContDiffAt ℝ 3 Φ x ∧ ‖fderiv ℝ (fderiv ℝ Φ) x‖ ≤ M ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) x‖ ≤ M} := by
    intro x hx
    refine mem_interior_iff_mem_nhds.mpr ?_
    filter_upwards [(hΦ x hx).eventually (by simp),(c2 x hx).norm.eventually_lt_const ((h2 x hx).trans_lt m2),
      (c3 x hx).norm.eventually_lt_const ((h3 x hx).trans_lt m3)] with y h h' h''
    exact ⟨h,h'.le,h''.le⟩
  obtain ⟨ε,hε,H⟩ := hK.exists_thickening_subset_open isOpen_interior sub
  refine ⟨ε,M,hε,by unfold M; positivity,fun κ hκ x hx => ?_⟩
  have m := interior_subset (H (mem_thickening_iff.mpr ⟨κ,hκ,hx⟩))
  exact m

theorem quadratic_family {Φ : E → ℝ} {K : Set E} (hK : IsCompact K)
    (hΦ : ∀ x ∈ K, ContDiffAt ℝ 3 Φ x) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ κ ∈ K, ∀ u v : E, ‖u‖ < ε → ‖v‖ < ε →
      Φ (κ+u) = 0 → fderiv ℝ Φ (κ+u) v = 0 → |Φ (κ+u+v)| ≤ C*‖v‖^2 ∧
      ∀ u' : E, ‖u'‖ < ε → Φ (κ+u') = 0 → fderiv ℝ Φ (κ+u') v = 0 →
        |Φ (κ+u+v)-Φ (κ+u'+v)| ≤ C*‖v‖^2*‖u-u'‖ := by
  obtain ⟨ε,M,hε,hM,H⟩ := uniform_jets hK hΦ
  refine ⟨ε/2,M,by positivity,hM,?_⟩
  intro κ hκ u v hu hv z1 z2
  have mem {u : E} (hu : ‖u‖ < ε/2) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : κ+u+s • v ∈ ball κ ε := by
    rw [mem_ball,dist_eq_norm,show κ+u+s • v-κ = u+s • v by abel]
    have : ‖s • v‖ ≤ ‖v‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2
    linarith [norm_add_le u (s • v)]
  have line (u : E) (s : ℝ) : HasDerivAt (fun s : ℝ => κ+u+s • v) v s := by
    simpa using ((hasDerivAt_id' s).smul_const v).const_add (κ+u)
  have D1 {u : E} (hu : ‖u‖ < ε/2) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun s : ℝ => Φ (κ+u+s • v)) (fderiv ℝ Φ (κ+u+s • v) v) s :=
    ((H κ hκ _ (mem hu hs)).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (line u s)
  have D2 {u : E} (hu : ‖u‖ < ε/2) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun s : ℝ => fderiv ℝ Φ (κ+u+s • v) v)
        (fderiv ℝ (fderiv ℝ Φ) (κ+u+s • v) v v) s := by
    have d : HasDerivAt (fun s : ℝ => fderiv ℝ Φ (κ+u+s • v)) (fderiv ℝ (fderiv ℝ Φ) (κ+u+s • v) v) s :=
      (((H κ hκ _ (mem hu hs)).1.fderiv_right (m := 2) (by norm_num)).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt s (line u s)
    simpa using d.clm_apply (hasDerivAt_const s v)
  constructor
  · have k := second_order_bound (A := M*‖v‖^2) (fun s hs => D1 hu hs) (fun s hs => D2 hu hs)
      (by simpa using z1) (by simpa using z2) (fun s hs => by
        refine ((fderiv ℝ (fderiv ℝ Φ) (κ+u+s • v)).le_opNorm₂ v v).trans ?_
        rw [mul_assoc,← sq]
        exact mul_le_mul_of_nonneg_right (H κ hκ _ (mem hu hs)).2.1 (by positivity))
    simpa using k
  intro u' hu' z1' z2'
  have k := second_order_bound (A := M*‖v‖^2*‖u-u'‖) (fun s hs => (D1 hu hs).sub (D1 hu' hs))
    (fun s hs => (D2 hu hs).sub (D2 hu' hs)) (by simp [z1,z1']) (by simp [z2,z2']) (fun s hs => by
      have l := (convex_ball κ ε).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (f := fderiv ℝ (fderiv ℝ Φ)) (C := M)
        (fun x hx => (((H κ hκ x hx).1.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
          (by norm_num)).differentiableAt (by simp)) (fun x hx => (H κ hκ x hx).2.2)
        (mem hu' hs) (mem hu hs)
      rw [show κ+u+s • v-(κ+u'+s • v) = u-u' by abel] at l
      have e := (fderiv ℝ (fderiv ℝ Φ) (κ+u+s • v)-fderiv ℝ (fderiv ℝ Φ) (κ+u'+s • v)).le_opNorm₂ v v
      simp only [sub_apply] at e
      refine e.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right l (norm_nonneg v))
        (norm_nonneg v)).trans (le_of_eq (by ring))))
  simpa using k

end SteklovLean.Realization.Finite.InitialError
