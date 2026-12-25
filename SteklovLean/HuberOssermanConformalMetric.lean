module

public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.Topology.VectorBundle.Riemannian
public import SteklovLean.HuberOssermanBridge

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
-/

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.RegularEndGraph
end SteklovLean.RegularEndGraph

@[expose] public section

/-!
# The explicit continuous conformal metric model

This file packages the coordinate expression `lambda (dt² + dtheta²)` as an actual continuous
Riemannian metric on a trivial finite-dimensional bundle.  It is a coordinate/model bridge only:
it does not construct a metric on the tangent bundle of a geometric end, prove Huber or Osserman,
or identify a paper end with these coordinates.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 100000

open scoped InnerProductSpace ENNReal
open InnerProductSpace
open Bornology
open MeasureTheory

namespace SteklovLean.HuberOssermanConformal

open SteklovLean.RegularEndGraph
open SteklovLean.HuberOssermanBridge


/- The scalar multiple used by the conformal model, kept as a `BilinForm` so that determinant
  and density statements can consume the same object as the bundled metric. -/


/- The bundled metric and the corresponding bilinear form have the same pointwise scalar form.
  The statement is deliberately pointwise because the bundled inner has a continuous-linear-map
  codomain, whereas `LinearMap.BilinForm` uses an ordinary linear-map codomain. -/

/- The explicit pole-coordinate differential pulls the Euclidean plane metric back to the
   conformal metric on the `WithLp 2` cylinder model.  The `ofLp` maps are written out so that
   this is an actual metric identity on the stated model carrier, rather than an identification
   of the carrier's normed-space structure with a geometric end. -/

/- The explicit pole map is conformal on the `WithLp` cylinder model.  This is the flat model's
   genuine `ConformalAt` statement; it does not identify the model with a geometric end chart. -/

/- The factor selected by Mathlib's conformality witness is the explicit model factor.  The
   equality is on the flat `WithLp` carrier and is not an intrinsic metric asymptotic. -/

/- The following determinant identity is the finite-dimensional algebra needed before a genuine
  chart-volume calculation.  It is stated for an arbitrary bilinear form and two-element basis,
  so it does not manufacture a preferred global frame or identify this model with a surface
  tangent bundle. -/

/- Taking the nonnegative square root gives the corresponding two-dimensional density scaling.
  This is the algebraic precursor to a chart-volume formula; it is not a measure-pullback
  theorem. -/

/- This is the exact two-dimensional density scaling for the bundled conformal metric.  It is
  still a model-carrier statement; no chart-volume or Hausdorff-area theorem is inferred. -/

/- A future geometric conformal chart can be consumed through Mathlib's intrinsic conformal
  factor: its differential pulls the Euclidean cylinder pairing back to that factor times the
  cylinder pairing.  This is a pointwise differential theorem, not a construction of the chart,
  its metric, or its Laplace--Beltrami operator. -/

/- In the two-dimensional cylinder source, the same pointwise conformality has the exact
  Hausdorff-density consequence for the tangent linear map.  The theorem uses only the standard
  finite-dimensional Gram determinant API; it remains a tangent-level statement and does not
  assert a nonlinear area formula for a conformal chart. -/

/- The corresponding flat Jacobian density is exactly the same growing model factor. -/

/- The same normDet identity for a conformal map whose source and target are both the complex
   plane.  This specialization is the exact form consumed by the equal-dimensional change of
   variables theorem below; it is still a theorem about a supplied flat chart, not Huber
   uniformization or an induced area measure on a surface. -/

/- Complex inversion has the expected squared conformal scale.  This is still a flat chart
   calculation, but it makes the puncture-side density explicit for the tail consumers. -/
theorem conformalFactorAt_reciprocal_eq_inv_norm_four {z : ℂ} (hz : z ≠ 0) :
    conformalFactorAt (HuberOssermanBridge.conformalAt_reciprocal z hz) =
      (‖z‖⁻¹) ^ 4 := by
  have hfd := (hasDerivAt_inv hz).hasFDerivAt.restrictScalars ℝ
  have h := conformalFactorAt_inner_eq_mul_inner'
    (HuberOssermanBridge.conformalAt_reciprocal z hz) (1 : ℂ) (1 : ℂ)
  rw [hfd.fderiv] at h
  calc
    conformalFactorAt (HuberOssermanBridge.conformalAt_reciprocal z hz) =
        ‖z‖⁻¹ * ‖z‖⁻¹ * (‖z‖⁻¹ * ‖z‖⁻¹) := by
      simpa [real_inner_self_eq_norm_sq, norm_inv, pow_two] using h.symm
    _ = (‖z‖⁻¹) ^ 4 := by ring

/- Along the explicit puncture coordinate, the puncture Jacobian square and reciprocal-chart
   conformal factor combine to the growing cylinder density. -/

/- The same chain-density identity descends to the actual angular quotient. -/

/- The named cylinder density is also the squared radius of the explicit pole carrier. -/

/- The same exact density identity can be read on a supplied annular chart after transporting
   the explicit pole carrier.  This remains a model/chart seam: no induced geometric metric is
   being constructed or identified here. -/

/- For a globally differentiable injective complex conformal map, the preceding density identity
   feeds directly into Mathlib's equal-dimensional change-of-variables theorem.  The map and its
   conformality are supplied; this is a chart-level consumer and makes no claim that a geometric
   end has such a chart. -/

/- The tail-local form is the one needed for a chart whose domain is only an annular or
   punctured-disk region.  Equality of the two densities is used only almost everywhere for the
   restricted source measure; no extension across the omitted boundary is introduced. -/

/- The reciprocal pole chart now has a concrete tail-level measure consumer.  The source and
   target are the explicit flat punctured-disk and exterior carriers; this is not an induced-area
   statement for a surface end. -/

/- The corresponding nonnegative test-function form is the exact integral consumer for a
   measurable chart-tail.  It is still an equal-dimensional supplied-chart statement: no surface
   measure or intrinsic end geometry is introduced by this rewrite. -/

/- The reciprocal tail has the matching integral consumer.  Its source and target are still
   explicit flat carriers, so this is not an intrinsic area or end-volume statement. -/

/- The equal-dimensional Jacobian theorem can be stated directly with Mathlib's intrinsic
   `normDet` density.  This is the precise measure bridge available for a supplied conformal
   carrier; it is not a codimension-one graph area formula and does not construct a
   geometric end. -/

/- The same equal-dimensional bridge in integral form exposes a supplied conformal factor directly.
   The determinant-to-`normDet` rewrite is the only geometric input here; all hypotheses remain
   explicit, so this theorem is a consumer for a future chart rather than a chart construction. -/

/- The factor selected by Mathlib's existential definition is uniquely recovered from the
  squared norm of the derivative on one unit cylinder direction.  This makes the factor's
  continuity available when a separately supplied conformal chart has a continuous derivative;
  it still does not construct such a chart from a geometric end. -/


/- This is the exact bundled consumer for a future supplied conformal chart: once its conformality
  and one continuous derivative direction are available, the explicit continuous model metric has
  the chart's pullback inner product.  The chart and its geometric identification remain inputs. -/

/- The inverse metric scaling needed when a covector is raised with the conformal form.  This is
an algebraic model theorem: the scalar `c` and the covector are supplied independently, so it does
not construct a geometric gradient or a Laplace--Beltrami operator. -/


/- The metric dual has the inverse conformal length scaling.  This is the norm-level consumer
   needed before a genuine chart gradient can be compared with a flat coordinate gradient; the
   covector and the positive scale are still supplied on the explicit model carrier. -/

/- Squaring the preceding identity and multiplying by the conformal scale gives the exact
   inverse-weight energy factor.  It is still a finite-dimensional algebraic statement, not an
   intrinsic Sobolev or Laplace--Beltrami theorem. -/

/- Applying the energy identity to an actual scalar differential is the first function-level
   consumer of the model dual.  It still uses only a supplied finite-dimensional derivative and
   does not identify this representative with a geometric gradient on a surface. -/

/- In the named flat pole model, the inverse conformal energy factor is exactly `exp (-2t)`.
   This is the explicit weighted-to-flat formula, still before any geometric-end identification. -/

/- The named flat pole-coordinate model has exactly the expected `exp (2t)` square-root
  determinant in the named Cartesian orthonormal basis. -/


end SteklovLean.HuberOssermanConformal

section AxiomCheck


end AxiomCheck
