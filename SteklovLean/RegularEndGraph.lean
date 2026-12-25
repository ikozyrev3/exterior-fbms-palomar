module

public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# The first-order metric of a graphical end

Paper 1 defines a regular end as a graph `X ↦ (X, f X)` outside a compact set.  Before one can
construct its conformal cylinder, the induced metric has the exact first-order formula

`g_X(v,w) = ⟪v,w⟫ + Df(X)(v) Df(X)(w)`.

This file formalizes precisely that elementary graph calculation, using the Euclidean `L²`
product `WithLp 2 (E × ℝ)`.  It does **not** construct a graph end, prove the graph is embedded,
derive the regular-end asymptotics, or produce a conformal coordinate.  In particular it does not
transfer flat harmonicity or identify the paper's Riemannian gradient.
-/

open scoped InnerProductSpace
open scoped Function
open scoped NNReal
open scoped Topology
open scoped Pointwise
open MeasureTheory
open MeasureTheory.Measure Metric
open Filter
open Set

noncomputable section

namespace SteklovLean.RegularEndGraph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

instance circleFact : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩


/-- The open exterior planar base domain `R < |X|` used by a graphical regular end. -/
abbrev exteriorBase (R : ℝ) := {x : WithLp 2 (ℝ × ℝ) // R < ‖x‖}


/- A compact coordinate patch of a Lipschitz graph has finite two-dimensional Hausdorff measure.
This is a carrier/measure prerequisite for a nonlinear graph area formula: it does not
identify that measure with the pointwise `sqrt(det g)` density. -/


/- The preceding estimate has a converse with the same explicit distortion factor.  It uses only
the base projection of the graph map and the scalar approximation remainder, so it is a genuine
local bi-Lipschitz comparison with the frozen tangent image; it still does not identify either
side with a Hausdorff area measure. -/


/- The preceding coarse comparison can consume the exact Hausdorff measure of the frozen tangent
   image.  This exposes the pointwise `normDet` factor on an approximation patch, but is still an
   inequality and not the nonlinear codimension-one area formula. -/


/- The reverse comparison likewise exposes the exact frozen tangent `normDet` factor.  It is a
   lower coarse bound for the nonlinear graph image, not the variable-density area formula. -/


/- An order-closed squeeze engine for the countable tangent-partition route.  It isolates exactly
the two convergence premises of a nonlinear area formula: the frozen tangent-density
sums must converge to a source integral, and the common distortion factors must converge to one. -/


/- A uniform-precision specialization is the form consumed by an eventual tangent-limit
   argument: every measurable piece has the same prescribed positive error.  It is still only
   the covering input; no Hausdorff-area limit is inferred from it. -/


/- A countable approximation cover can now be consumed at the level of an honest upper measure
   estimate.  This is deliberately one-sided: it does not sum tangent densities as a lower bound,
   and it does not identify graph Hausdorff measure with induced area. -/

/- Under an explicitly measurable disjoint cover, the reverse local comparisons can also be
   summed.  The varying tangent densities stay inside the source-side `tsum`; this is not an
   integral formula and the common distortion factor is not silently cancelled. -/


/- The global polar change-of-variables theorem also has the compact-patch form needed by an
   actual exhaustion argument.  This is an exact Euclidean Jacobian statement on the named polar
   target; it does not identify the patch with a regular end or with an induced surface measure. -/

/- Combining the preceding polar Jacobian with the volume-preserving `WithLp` product
   equivalence gives the exact restricted change of variables for the graph parametrization.  The
   target is the Cartesian base image of the patch; no surface-area or end identification is used. -/

/-- The unit radial coordinate vector in the Euclidean plane. -/
def polarRadial (θ : ℝ) : WithLp 2 (ℝ × ℝ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (Real.cos θ, Real.sin θ)

/-- The angular coordinate vector at radius `r` in the Euclidean plane. -/
def polarAngular (r θ : ℝ) : WithLp 2 (ℝ × ℝ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (-r * Real.sin θ, r * Real.cos θ)

/-- The height of a graphical end in the displayed polar parameter.  This is a local coordinate
reading of a supplied graph height; it does not assert that an exterior graph domain is an end. -/
def polarBase (r θ : ℝ) : WithLp 2 (ℝ × ℝ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (r, θ))


/- The base image of a measurable polar patch is measurable once the source is restricted to the
   genuine open polar target.  This is a carrier-level measurable-embedding fact, not an area
   formula or a statement about a geometric end. -/


/-- The height of a graphical end in the displayed polar parameter.  This is a local coordinate
reading of a supplied graph height; it does not assert that an exterior graph domain is an end. -/
def polarHeight (f : WithLp 2 (ℝ × ℝ) → ℝ) (r θ : ℝ) : ℝ :=
  f ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (r, θ)))


/-- A Fréchet derivative of the graph height gives the actual radial derivative of its polar
reading.  This is the chain-rule bridge needed to use the differentiated logarithmic regular-end
expansion in the already proved metric estimates. -/
theorem hasDerivAt_polarHeight_radial
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {r θ : ℝ} {f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    (hf : HasFDerivAt f f'
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (r, θ)))) :
    HasDerivAt (fun s : ℝ ↦ polarHeight f s θ) (f' (polarRadial θ)) r := by
  have hline : HasDerivAt (fun s : ℝ ↦ (s, θ)) (1, 0) r :=
    (hasDerivAt_id r).prodMk (hasDerivAt_const r θ)
  have h := (hf.comp r
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp r
      ((hasFDerivAt_polarCoord_symm (r, θ)).comp r hline.hasFDerivAt))).hasDerivAt
  simpa [polarHeight, polarRadial, Function.comp_def, ContinuousLinearMap.comp_apply,
    fderivPolarCoordSymm] using h


/-- A Fréchet derivative of the graph height gives the actual angular derivative of its polar
reading.  Together with the radial theorem, this is the direct local chain-rule link from polar
regular-end expansions to the two derivative inputs of the graph metric formula. -/
theorem hasDerivAt_polarHeight_angular
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {r θ : ℝ} {f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    (hf : HasFDerivAt f f'
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (polarCoord.symm (r, θ)))) :
    HasDerivAt (fun s : ℝ ↦ polarHeight f r s) (f' (polarAngular r θ)) θ := by
  have hline : HasDerivAt (fun s : ℝ ↦ (r, s)) (0, 1) θ :=
    (hasDerivAt_const θ r).prodMk (hasDerivAt_id θ)
  have h := (hf.comp θ
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp θ
      ((hasFDerivAt_polarCoord_symm (r, θ)).comp θ hline.hasFDerivAt))).hasDerivAt
  simpa [polarHeight, polarAngular, Function.comp_def, ContinuousLinearMap.comp_apply,
    fderivPolarCoordSymm] using h


/-- The literal radial and angular coordinate vectors, transported to the Euclidean `L²`
coordinate source, form a two-element orthonormal basis.  Naming this basis allows the standard
Gram-determinant theorem to compute the actual tangent area factor without introducing a surface
measure or a nonlinear change-of-variables claim. -/
noncomputable def polarCoordinateOrthonormalBasis :
    OrthonormalBasis (Fin 2) ℝ (WithLp 2 (ℝ × ℝ)) :=
  ((OrthonormalBasis.singleton (Fin 1) ℝ).prod
    (OrthonormalBasis.singleton (Fin 1) ℝ)).reindex
    (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2)

/-- The first named polar-coordinate basis vector is the transported radial coordinate vector. -/
theorem polarCoordinateOrthonormalBasis_zero :
    polarCoordinateOrthonormalBasis 0 = WithLp.toLp 2 (1, 0) := by
  unfold polarCoordinateOrthonormalBasis
  rw [OrthonormalBasis.reindex_apply]
  rw [show (0 : Fin 2) = Fin.castAdd 1 0 by rfl,
    finSumFinEquiv_symm_apply_castAdd]
  simp

/-- The second named polar-coordinate basis vector is the transported angular coordinate vector. -/
theorem polarCoordinateOrthonormalBasis_one :
    polarCoordinateOrthonormalBasis 1 = WithLp.toLp 2 (0, 1) := by
  unfold polarCoordinateOrthonormalBasis
  rw [OrthonormalBasis.reindex_apply]
  rw [show (1 : Fin 2) = Fin.last 1 by rfl, finSumFinEquiv_symm_last]
  simp


/-- The polar angular vector is the radius-scaled quarter-turn of the named Cartesian basis. -/
theorem polarAngular_eq_neg_r_sin_smul_basis_add_r_cos_smul_basis (r θ : ℝ) :
    polarAngular r θ = (-r * Real.sin θ) • polarCoordinateOrthonormalBasis 0 +
      (r * Real.cos θ) • polarCoordinateOrthonormalBasis 1 := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
  apply e.injective
  simp [e, polarAngular, polarCoordinateOrthonormalBasis_zero,
    polarCoordinateOrthonormalBasis_one,
    WithLp.prodContinuousLinearEquiv_symm_apply]


/- The Cartesian coordinate density is everywhere at least the base Euclidean density.  This is
   a nondegeneracy fact for the explicit coordinate candidate, not a graph area formula. -/


/- The nonnegative version preserves the same lower bound and can therefore be used directly as a
   `withDensity` weight. -/


/- On a compact source patch, the actual `fderiv`-based graph density has uniformly
   small oscillation.  This is a convergence prerequisite for tangent partitions,
   not an area formula or an identification with induced/Hausdorff measure. -/

/- The same compact source patch carries a finite ordinary-volume integral of the actual
   tangent density.  This is the local integrability input for dominated-convergence arguments,
   not a pushforward or induced-area statement. -/

/- The form needed on individual measurable tangent-partition pieces: a measurable subset of a
   compact patch inherits integrability of the same actual density. -/

/- The frozen tangent maps selected from a compact C¹ source patch lie in a compact set of
   actual derivatives.  The global continuity of the graph norm determinant therefore gives the
   uniform continuity needed to compare nearby frozen tangent densities. -/

/- The equal-dimensional Jacobian file contains the same density-point argument only for
   endomorphisms.  This scalar version repeats that argument with the actual target `ℝ`, so the
   graph-height derivative slot is not obtained by an invalid E -> E coercion. -/

/- Uniform continuity of the tangent density now consumes the scalar derivative estimate on a
   measurable approximation piece.  The frozen derivative membership is explicit, so this is a
   genuine almost-everywhere density comparison and not an implicit area formula. -/

/- The compact-source integrability input can now be decomposed over the same measurable
   tangent-partition pieces.  This is an exact Bochner integral identity, not a claim that the
   pieces already carry frozen tangent densities or that their graph images have Hausdorff area. -/

/- The same measurable partition has an exact real-volume tsum identity.  This is the finite
   measure majorant for summing the local density errors; it is not a graph-area identity. -/

/- A local error bound can now be summed over the whole measurable partition.  The conclusion is
   deliberately stated for the tsum of local differences; identifying that difference with an
   actual integral minus a frozen-density tsum needs separate summability of the frozen terms. -/

/- Frozen tangent set integrals are summable when the frozen maps are selected from the compact
   derivative image.  This is the summability premise for rewriting a tsum of local
   differences as an actual integral minus a frozen-density tsum. -/

/- With the frozen terms known to be summable, the summed local error estimate becomes an actual
   global coordinate-density estimate.  The local bounds remain explicit hypotheses: this theorem
   does not manufacture the nonlinear graph area formula. -/

/- An almost-everywhere density comparison on one finite compact piece has the corresponding
   integral error bound.  The frozen term is kept as its set integral here; converting it to
   `normDet * volume` is a separate affine/calibration step. -/

/- The same integral estimate with the uniform-continuity modulus supplied explicitly.  This is
   the reusable form for a whole partition: one modulus can be applied to every frozen tangent
   selected from the compact derivative image. -/

/- A compact C¹ source patch now admits a genuine uniform tangent partition whose actual and
   frozen coordinate-density integrals differ by the chosen ε-volume error on every piece.  The
   nonempty-source premise is retained because it is what makes each selected frozen derivative
   an element of the compact derivative image rather than an arbitrary witness. -/

/- The uniform partition consumer and the global summation consumer compose into an explicit
   existential coordinate-density approximation theorem.  Its hypotheses still expose exactly
   the compact C¹ coordinate patch; no geometric area identification is hidden in the result. -/

/- The existential partition can also be requested below any prescribed positive error scale.
   This gives the quantifier shape needed to build distortion factors converging to one; it still
   supplies no convergence of the frozen density sums or nonlinear area formula. -/

/- The two preceding consumers compose into the exact one-piece statement needed by a future
   tangent-partition limit: derivative approximation gives an integral error after the compact
   uniform-continuity modulus is made explicit. -/


/- The explicit Cartesian candidate dominates base volume.  This is a coordinate-measure
   comparison only; it does not identify the candidate with Hausdorff or induced area. -/

/- The Cartesian coordinate candidate and base volume have the same null sets.  This is a
   measure-class statement for the explicit coordinate construction only, not an area formula. -/


/- The coarse tangent comparison has a normalized-Hausdorff form whose source measure is the
   ordinary coordinate volume.  The conversion is explicit: the same positive Hausdorff
   normalizing scalar multiplies both raw two-dimensional Hausdorff measures, while `μHE[2]` on
   the two-dimensional source is exactly `volume`.  This remains a coarse inequality, not the
   nonlinear graph area formula. -/

/- The matching lower coarse comparison has the same source-volume normalization.  It remains a
   one-sided bound for the frozen tangent density, not an identification with nonlinear graph
   area. -/

/- The countable upper comparison can likewise be expressed with ordinary source volume.  This
   exposes the source-side frozen-density tsum needed by a future partition limit, but remains
   one-sided coarse control and not a nonlinear area formula. -/

/- The reverse countable comparison has the same ordinary source-volume normalization.  The
   cover remains explicitly measurable and pairwise disjoint, and this is still only a coarse
   lower bound rather than the nonlinear graph area formula. -/

/- The normalized countable bounds can be consumed together without hiding their distinct
   hypotheses: the lower side needs a measurable disjoint cover, while the upper side only needs
   a cover.  This is a coarse squeeze package, not the nonlinear area formula. -/

/- The countable coarse squeeze becomes an exact Hausdorff-measure identification only after the
   two independent limits are supplied: the frozen tangent-density sums must converge, and the
   common distortion factors must converge to one.  Keeping these premises explicit prevents this
   consumer from masquerading as the nonlinear area formula. -/

/- The distortion-factor convergence used above follows from the simpler analytic condition
   `c k → 0`.  This is only scalar ENNReal continuity; it does not supply the density-sum limit. -/

/- The global partition error estimate has a direct sequential consumer.  This is the honest
   frozen-density limit: it uses only the scalar error bound and does not identify the limit with
   Hausdorff measure or an induced graph area. -/

/- Choosing the approximation scale as `1 / (k + 1)` turns the preceding arbitrary-scale
   partition theorem into one honest sequence.  The returned data are still coordinate patches
   and supplied tangent maps; no geometric end or nonlinear area identification is inferred. -/

/- The sequence package and the scalar squeeze consumer compose without any hidden choice of a
   graph-area measure: the frozen coordinate sums converge to the coordinate-density integral. -/

/- The real frozen set-integral limit has an ENNReal counterpart.  This is the typed conversion
   needed by the countable Hausdorff squeeze above: each frozen integrand is a nonnegative
   constant, its set integral is converted using finite compact-source measure, and Mathlib's
   `ofReal_tsum_of_nonneg` is applied only after genuine real summability has been established.
   No nonlinear area formula or induced graph measure is hidden in this conversion. -/

/- The preceding ENNReal conversion now closes the compact C¹ graph area theorem.  The proof
   consumes the countable frozen-density squeeze and its vanishing distortion factors; it is a
   genuine Hausdorff-measure identity for this Euclidean graph map.  It remains a coordinate graph
   theorem: no induced metric on a paper surface, conformal end, or Huber--Osserman input is
   inferred from it. -/

/- A bounded measurable source has compact closure in the finite-dimensional graph domain, so the
   compact theorem immediately gives the bounded-source form.  This is the first noncompact
   bookkeeping extension of the coordinate graph formula; it still says nothing about the paper's
   exterior end, polar exhaustion, or induced geometric area. -/

/- The bounded-source identity extends to an arbitrary measurable source whenever the named
   coordinate density is integrable there.  The proof uses the canonical disjointed closed-ball
   exhaustion, so it is a genuine noncompact graph-carrier theorem.  It still concerns the explicit
   Euclidean graph map and coordinate density only; no intrinsic end or induced-area statement is
   inferred. -/

/- The same exhaustion gives the genuinely noncompact ENNReal formula, without assuming that the
   total coordinate area is finite.  Each bounded piece is converted from the real integral using
   compact local integrability, and the disjointed exhaustion handles both possible infinite sums. -/

/- The arbitrary-source graph-area identity now has a polar-carrier form.  The source remains a
   measurable subset of the genuine polar target, and the right side is deliberately the Cartesian
   base-image integral; the polar Jacobian and any intrinsic end identification stay separate. -/

/- A compact polar patch has a compact Cartesian base image, so the compact Cartesian graph-area
   theorem applies to its actual polar graph image.  The right-hand side is intentionally written
   over that Cartesian base image; the polar Jacobian change of variables and any geometric-end
   identification remain separate obligations. -/


/- The graph pullback form is strictly positive on every nonzero direction.  This is the
pointwise positive-definiteness prerequisite for a metric on the parameter domain; it does not
construct an induced metric on the graph image. -/

/- The same pointwise form vanishes exactly on the zero direction. -/

/-! ## Polar coordinate components in the graphical plane -/


theorem inner_polarRadial_self (θ : ℝ) :
    ⟪polarRadial θ, polarRadial θ⟫_ℝ = 1 := by
  rw [show polarRadial θ =
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (Real.cos θ, Real.sin θ) by rfl]
  rw [WithLp.prod_inner_apply]
  change Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- The radial polar direction has Euclidean norm one. -/
theorem norm_polarRadial (θ : ℝ) : ‖polarRadial θ‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_polarRadial_self]
  norm_num

/-- At positive radius, the planar base point of the polar parametrization has norm `r`. -/
theorem norm_polarBase (r θ : ℝ) (hr : 0 < r) : ‖polarBase r θ‖ = r := by
  rw [show polarBase r θ =
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
        (r * Real.cos θ, r * Real.sin θ) by rfl]
  rw [norm_eq_sqrt_real_inner, WithLp.prod_inner_apply]
  change Real.sqrt ((r * Real.cos θ) * (r * Real.cos θ) +
    (r * Real.sin θ) * (r * Real.sin θ)) = r
  have hsq : (r * Real.cos θ) * (r * Real.cos θ) +
      (r * Real.sin θ) * (r * Real.sin θ) = r ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [hsq, Real.sqrt_sq_eq_abs, abs_of_pos hr]


theorem inner_polarAngular_self (r θ : ℝ) :
    ⟪polarAngular r θ, polarAngular r θ⟫_ℝ = r ^ 2 := by
  rw [show polarAngular r θ =
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
        (-r * Real.sin θ, r * Real.cos θ) by rfl]
  rw [WithLp.prod_inner_apply]
  change (-r * Real.sin θ) * (-r * Real.sin θ) +
    (r * Real.cos θ) * (r * Real.cos θ) = r ^ 2
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- At positive radius, the angular polar direction has Euclidean norm `r`. -/
theorem norm_polarAngular (r θ : ℝ) (hr : 0 < r) : ‖polarAngular r θ‖ = r := by
  rw [norm_eq_sqrt_real_inner, inner_polarAngular_self, Real.sqrt_sq_eq_abs, abs_of_pos hr]


/- The leading term itself has the corresponding inverse-square estimate once the exterior
radius is at least one.  This is the quantitative source-side consumer needed when the residual
Hessian is supplied separately; it is not an estimate for the geometric end. -/

/- The source-side leading estimate now feeds the normal-coefficient consumer directly.  The
residual Hessian rate is still an explicit hypothesis, so this is not a geometric end estimate. -/


/- The following identity is the finite-dimensional Parseval step needed to compare the
explicit graph normal with the Cartesian metric determinant.  It is an inner-product identity
for the supplied `L²` coordinate basis, not an area formula. -/


/- The actual polar graph-metric determinant scales by `r²` relative to the Cartesian
orthonormal basis.  This is an exact finite-dimensional coordinate identity, not an induced
area formula or an intrinsic curvature statement. -/


/- The signed coordinate Gaussian-curvature candidate respects the angular quotient.  This is
an exact coordinate identity only; it is not an intrinsic curvature periodicity theorem. -/

/- The signed coordinate Gaussian-curvature candidate descends pointwise through the angular
quotient.  This is a coordinate representative only; it is not an intrinsic curvature function. -/

/- Pullback along the quotient map recovers the signed coordinate candidate exactly. -/

/- The signed coordinate curvature candidate is continuous away from the polar origin.  The
denominator is nonzero by the exact pointwise metric nondegeneracy theorem; no intrinsic
curvature interpretation is used. -/

/- The descended signed coordinate curvature candidate is continuous on every positive-radius
circle.  This is continuity of a quotient representative, not a surface-curvature theorem. -/

/- Compactness of the quotient circle gives integrability of the descended signed coordinate
curvature candidate.  This is only Haar-circle integrability, not an intrinsic curvature claim. -/

/- The angular integral of the descended signed coordinate curvature candidate is exactly its
one-period real-coordinate integral.  This is quotient transport only. -/

/- Haar integration on the quotient is the normalized one-period integral of the signed
coordinate curvature candidate.  No radial integration or intrinsic curvature identity is used. -/

/- On positive-radius points, the polar and Cartesian coordinate curvature candidates are the
same quotient.  This uses only the two exact determinant change-of-basis identities above; it is
not an intrinsic Gauss-curvature identification. -/


/- The named polar area-density candidate also descends through the angular quotient.  It remains
the square root of a coordinate determinant, not an induced area density. -/

/- The positive coordinate area-density candidate descends pointwise through the angular quotient.
It remains a coordinate density and is not identified with induced graph area. -/

/- Pullback along the quotient map recovers the positive coordinate area density exactly. -/

/- The positive coordinate area density is continuous on the positive-radius coordinate domain.
This is still the square root of a coordinate determinant, not induced area. -/

/- The descended positive coordinate area density is continuous on every positive-radius circle.
No area-formula or graph-measure identification is involved. -/

/- Compactness of the quotient circle gives integrability of the descended positive coordinate
area density.  This does not identify it with graph Hausdorff area. -/

/- The angular integral of the descended positive coordinate area density is exactly its
one-period real-coordinate integral.  This is only a quotient fundamental-domain identity. -/

/- Haar integration on the quotient is the normalized one-period integral of the positive
coordinate area density.  This is not a graph area formula. -/

/- At nonnegative radius, the polar coordinate density is exactly the Euclidean polar Jacobian
`r` times the Cartesian graph coordinate density.  This is still a pointwise coordinate identity;
it is not the nonlinear graph area formula. -/

/- The polar coordinate density therefore dominates the ordinary polar Jacobian.  This is a
   source-coordinate nondegeneracy estimate only; it does not identify the density with graph
   Hausdorff measure or an induced surface measure. -/

/- The preceding pointwise density relation also transports the full nonnegative integral through
the standard polar Jacobian.  The graph map remains only a coordinate parametrization here: this
does not identify either side with Hausdorff or induced surface measure. -/

/- The compact graph transport also carries the actual polar tangent density.  This is the local
   restricted form of the global density identity below, with the ambient test pulled back through
   the graph base projection; it remains a coordinate graph statement and does not identify either
   side with induced or Hausdorff area on a geometric end. -/

/- The compact polar transport extends to arbitrary measurable sources.  The proof uses the
   measurable polar change-of-variables theorem and the volume-preserving `WithLp` equivalence;
   no compactness or intrinsic-area identification is hidden in this statement. -/

/- Combining the compact Cartesian graph-area theorem with the restricted density transport gives
   an exact ENNReal polar-coordinate formula.  This is the strongest local area consumer available
   on the explicit graph carrier; it still makes no identification with a geometric end or an
   intrinsic surface measure. -/

/- With explicit integrability of the Cartesian base density, the noncompact polar carrier has the
   expected Jacobian-weighted ENNReal area formula.  This is the faithful coordinate endpoint of
   this graph calculation; it is not an induced-area theorem for a geometric regular end. -/

/- The compact polar area formula also gives local finiteness of the actual Hausdorff carrier.
   This is a genuine measure prerequisite for later finite-curvature work on graph patches; it
   remains an explicit Euclidean graph statement and makes no geometric-end identification. -/


/- Mathlib's linear Hausdorff-image formula applies to each frozen tangent map.  This records the
exact tangent-level area factor and is not the nonlinear graph area
formula for `polarGraphMap`. -/


/- On an exterior polar strip, the explicit coordinate-area candidate dominates its raw product
   coordinate measure.  This is a genuine nondegeneracy comparison for the named source measure;
   it does not identify that measure with Hausdorff or induced graph area. -/

/- The polar coordinate candidate and raw strip measure therefore have the same null sets.  This
   remains a source-coordinate measure-class fact and does not identify either measure with graph
   area. -/


/- The exact nonlinear area formula, which is not proved in this module, has a direct consumer.  This
conditional theorem assumes only the measure equality itself and transports integrability of an
ambient test across the actual polar graph map.  It does not package the equality as a definition,
prove it from C¹ regularity, or identify any particular curvature representative. -/


/- This is the first finite-total-curvature-shaped consumer of that area formula.  The
ambient representative and its exact pullback to the coordinate Gaussian-curvature candidate are
kept as explicit inputs; neither intrinsic curvature nor the nonlinear area formula is inferred. -/


section AxiomCheck


/- The restricted density consumer is checked separately so its dependency surface cannot be
  hidden behind the preceding transport theorem. -/


end AxiomCheck

end SteklovLean.RegularEndGraph
