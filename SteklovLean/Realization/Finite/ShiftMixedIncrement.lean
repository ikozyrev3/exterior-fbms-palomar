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
public import Mathlib.Topology.MetricSpace.HolderNorm

@[expose] public section

/-! Mixed increments of fields on their original convex carrier. -/
noncomputable section
set_option autoImplicit false
open Set
namespace SteklovLean.Realization.Finite
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A mixed translation increment is linear in the translation and Hölder
in the separation. The entire parallelogram lies in the original carrier
by convexity. -/
theorem norm_mixed_translation_increment_le
    {T : Set E} (hT : Convex ℝ T) (ho : IsOpen T)
    (f : E → F) (hf : DifferentiableOn ℝ f T)
    {a H : ℝ}
    (hh : ∀ x ∈ T, ∀ y ∈ T,
      ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ H * ‖x-y‖^a)
    (x y h : E) (hx : x ∈ T) (hy : y ∈ T)
    (hxh : x+h ∈ T) (hyh : y+h ∈ T) :
    ‖(f (x+h)-f (y+h)) - (f x-f y)‖ ≤ H * ‖x-y‖^a * ‖h‖ := by
  let S := (fun z : E => x+z) ⁻¹' T ∩ (fun z : E => y+z) ⁻¹' T
  have hc : Convex ℝ S := by
    exact (hT.translate_preimage_right x).inter (hT.translate_preimage_right y)
  have h0 : (0:E) ∈ S := by simpa [S] using And.intro hx hy
  have hh' : h ∈ S := ⟨hxh,hyh⟩
  let g := fun z : E => f (x+z)-f (y+z)
  have hg (z : E) (hz : z ∈ S) :
      HasFDerivAt g (fderiv ℝ f (x+z)-fderiv ℝ f (y+z)) z := by
    have hd (w : E) (hw : w ∈ T) : HasFDerivAt f (fderiv ℝ f w) w :=
      ((hf w hw).differentiableAt (ho.mem_nhds hw)).hasFDerivAt
    have hi (w : E) : HasFDerivAt (fun z : E => w+z) (ContinuousLinearMap.id ℝ E) z := by
      convert (hasFDerivAt_id (𝕜 := ℝ) z).add_const w using 1
      ext t
      exact (add_comm _ _).symm
    have h := ((hd (x+z) hz.1).comp z (hi x)).sub ((hd (y+z) hz.2).comp z (hi y))
    have he : ((f ∘ fun w : E => x+w) - (f ∘ fun w : E => y+w)) = g := rfl
    rw [he] at h
    simpa only [ContinuousLinearMap.comp_id] using h
  have hb (z : E) (hz : z ∈ S) : ‖fderiv ℝ g z‖ ≤ H*‖x-y‖^a := by
    rw [(hg z hz).fderiv]
    simpa only [add_sub_add_right_eq_sub] using hh (x+z) hz.1 (y+z) hz.2
  have he := hc.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hg z hz).differentiableAt) hb h0 hh'
  simpa only [g, add_zero, sub_zero] using he

/-- The corresponding variable-shift increment estimate retains the mixed
Hölder term and the variation of the displacement separately. -/
theorem norm_variable_translation_increment_sub_le
    {S T : Set E} (hT : Convex ℝ T) (ho : IsOpen T)
    (f : E → F) (hf : DifferentiableOn ℝ f T)
    (d : E → E) {a H M : ℝ}
    (hm : ∀ x ∈ T, ‖fderiv ℝ f x‖ ≤ M)
    (hh : ∀ x ∈ T, ∀ y ∈ T,
      ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ H * ‖x-y‖^a)
    (hb : S ⊆ T) (hs : ∀ x ∈ S, ∀ y ∈ S, x+d y ∈ T)
    (x y : E) (hx : x ∈ S) (hy : y ∈ S) :
    ‖(f (x+d x)-f x)-(f (y+d y)-f y)‖ ≤
      M*‖d x-d y‖ + H*‖x-y‖^a*‖d y‖ := by
  have hd (w : E) (hw : w ∈ T) : DifferentiableAt ℝ f w :=
    (hf w hw).differentiableAt (ho.mem_nhds hw)
  have h1 := hT.norm_image_sub_le_of_norm_fderiv_le hd hm (hs x hx y hy) (hs x hx x hx)
  have h2 := norm_mixed_translation_increment_le hT ho f hf hh
    x y (d y) (hb hx) (hb hy) (hs x hx y hy) (hs y hy y hy)
  have he : (f (x+d x)-f x)-(f (y+d y)-f y) =
      (f (x+d x)-f (x+d y)) + ((f (x+d y)-f (y+d y))-(f x-f y)) := by abel
  rw [he]
  calc
    _ ≤ ‖f (x+d x)-f (x+d y)‖ + ‖(f (x+d y)-f (y+d y))-(f x-f y)‖ := norm_add_le _ _
    _ ≤ _ := add_le_add (by simpa only [add_sub_add_left_eq_sub] using h1) h2

end SteklovLean.Realization.Finite


