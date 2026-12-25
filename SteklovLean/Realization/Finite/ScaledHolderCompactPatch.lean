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
public import Mathlib.Analysis.Calculus.TaylorIntegral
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
public import Mathlib.Analysis.Real.Pi.Bounds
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
public import SteklovLean.Realization.Finite.ScaledHolderDerivative

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
open Set
open scoped ENNReal ContDiff
namespace SteklovLean.Realization.Finite.ScaledHolder
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Reducing a physical scale on a fixed carrier reduces every weight. -/
theorem eScaledHolderNorm_scale_le_one (s : Set E) (k : ℕ) {a r : ℝ}
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hr1 : r ≤ 1) (f : E → F) :
    eScaledHolderNorm s k a r f ≤ eScaledHolderNorm s k a 1 f := by
  unfold eScaledHolderNorm
  apply add_le_add
  · apply Finset.sum_le_sum
    intro j hj
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    simpa only [one_pow] using pow_le_one₀ hr hr1
  · apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    simpa only [Real.one_rpow] using Real.rpow_le_one hr hr1 (by positivity : 0 ≤ (k:ℝ)+a)

theorem memScaledHolder_scale_le_one {s : Set E} {k : ℕ} {a r : ℝ}
    {f : E → F} (hf : MemScaledHolder s k a 1 f) (hr : 0 < r) (hr1 : r ≤ 1) :
    MemScaledHolder s k a r f :=
  ⟨hf.1,hf.2.1,hr,hf.2.2.2.1,(eScaledHolderNorm_scale_le_one s k hf.1.le hr.le hr1 f).trans_lt
    hf.2.2.2.2⟩

theorem scaledHolderNorm_scale_le_one {s : Set E} {k : ℕ} {a r : ℝ}
    {f : E → F} (hf : MemScaledHolder s k a 1 f) (hr : 0 < r) (hr1 : r ≤ 1) :
    scaledHolderNorm s k a r f ≤ scaledHolderNorm s k a 1 f :=
  ENNReal.toReal_mono hf.2.2.2.2.ne (eScaledHolderNorm_scale_le_one s k hf.1.le hr.le hr1 f)

/-- A smooth map on an open neighborhood of a compact convex patch has
finite original scaled norms on the open patch. -/
theorem memScaledHolder_smooth_compact_patch {s W : Set E}
    (hs : IsOpen s) (hc : Convex ℝ s) (hcomp : IsCompact (closure s))
    (hsub : closure s ⊆ W) (hW : IsOpen W) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f W) (k : ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    MemScaledHolder s k a 1 f := by
  have hsj : ∀ j : ℕ, eSupNormOn s (iteratedFDerivWithin ℝ j f s) < ⊤ := by
    intro j
    have hcont : ContinuousOn (fun x => ‖iteratedFDeriv ℝ j f x‖) (closure s) := by
      intro x hx
      exact ((hf.contDiffAt (hW.mem_nhds (hsub hx))).continuousAt_iteratedFDeriv
        (by simp : (j : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞))).norm.continuousWithinAt
    obtain ⟨C,hC⟩ := hcomp.bddAbove_image hcont
    apply lt_of_le_of_lt (b := ENNReal.ofReal C) _ ENNReal.ofReal_lt_top
    apply iSup_le
    intro x
    rw [iteratedFDerivWithin_of_isOpen j hs x.property]
    exact ENNReal.ofReal_le_ofReal (hC ⟨x,subset_closure x.property,rfl⟩)
  have hd : ∃ R : ℝ, 0 < R ∧ ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ R := by
    obtain ⟨R,hR⟩ := hcomp.isBounded.subset_closedBall (0:E)
    refine ⟨2*(max 1 R),by positivity,?_⟩
    intro x hx y hy
    have hx' := Metric.mem_closedBall.mp (hR (subset_closure hx))
    have hy' := Metric.mem_closedBall.mp (hR (subset_closure hy))
    linarith [dist_triangle x 0 y,dist_comm (0:E) y,le_max_right 1 R]
  obtain ⟨R,hR,hd⟩ := hd
  have hcont : ContDiffOn ℝ (k+1) f s := (hf.of_le (by simp)).mono
    (subset_closure.trans hsub)
  have hhol := lower_jet_holder_bound s hc hs.uniqueDiffOn hcont (Nat.lt_succ_self k)
    ha1.le hR hd (hsj (k+1))
  exact (memScaledHolder_iff_components s f k a 1).mpr
    ⟨ha,ha1,by norm_num,hcont.of_le (by exact_mod_cast Nat.le_succ k),
      fun j _ => hsj j,hhol.trans_lt ENNReal.ofReal_lt_top⟩

end SteklovLean.Realization.Finite.ScaledHolder


