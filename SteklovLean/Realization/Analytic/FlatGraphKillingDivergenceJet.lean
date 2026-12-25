module

public import SteklovLean.Realization.Analytic.FlatGraphFluxGeometry

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! Finite-jet and coordinate-derivative forms of the Euclidean
Killing-current identity for a graph.

For the convention in `graphMeanCurvatureSource` the scalar mean curvature is
half the divergence of `Df / W`; this file records the corresponding factor
explicitly. The planar theorem proves an actual coordinate divergence under
named `HasDerivAt` inputs, but deriving those inputs from a `C²` height and
transporting through the article's nonlinear conformal chart remain open. -/

noncomputable section
namespace Steklov.Realization.Analytic
open SteklovLean.CatenoidHarmonicEndData (dot3)

/-- The graph-normal component numerator `Df ⋅ K_parallel - K_z`. -/
def flatGraphKillingQ (px py kx ky kz : ℝ) : ℝ := px * kx + py * ky - kz


/-- The normal-component numerator along an actual one-parameter curve of
graph and Killing data. -/
def flatGraphKillingQCurve (px py kx ky kz : ℝ → ℝ) : ℝ → ℝ :=
  px * kx + py * ky - kz

/-- The two components of the graph current along a one-parameter curve. -/
def flatGraphKillingCurrentCurve
    (px py kx ky kz w : ℝ → ℝ) : ℝ → FlatGraphPlaneVector :=
  fun t =>
    let q := flatGraphKillingQCurve px py kx ky kz t
    (w t * kx t - px t * q / w t,
      w t * ky t - py t * q / w t)


/-- The derivative of the graph-normal numerator from the five scalar
derivatives along the curve. -/
def flatGraphKillingQCurveDerivative
    (px py kx ky px' py' kx' ky' kz' : ℝ → ℝ) (t : ℝ) : ℝ :=
  px' t * kx t + px t * kx' t + py' t * ky t + py t * ky' t - kz' t

/-- Quotient-rule derivative of both current components along a curve. The
denominator is left as an arbitrary differentiable nonzero graph weight;
the result can therefore be instantiated by `W=sqrt(1+|Df|²)`. -/
def flatGraphKillingCurrentCurveDerivative
    (px py kx ky kz w px' py' kx' ky' kz' w' : ℝ → ℝ)
    (t : ℝ) : FlatGraphPlaneVector := by
  let q := flatGraphKillingQCurve px py kx ky kz
  let q' := flatGraphKillingQCurveDerivative px py kx ky px' py' kx' ky' kz'
  exact
    (w' t * kx t + w t * kx' t -
        ((px' t * q t + px t * q' t) * w t - px t * q t * w' t) / w t ^ 2,
      w' t * ky t + w t * ky' t -
        ((py' t * q t + py t * q' t) * w t - py t * q t * w' t) / w t ^ 2)

/-- Actual one-variable chain rule for the graph Killing current. This turns
`HasDerivAt` data for the graph gradient, Killing field and weight into a
genuine derivative of the current, with no formal jet derivative assumed. -/
theorem hasDerivAt_flatGraphKillingCurrentCurve
    (px py kx ky kz w px' py' kx' ky' kz' w' : ℝ → ℝ) (t : ℝ)
    (hpx : HasDerivAt px (px' t) t) (hpy : HasDerivAt py (py' t) t)
    (hkx : HasDerivAt kx (kx' t) t) (hky : HasDerivAt ky (ky' t) t)
    (hkz : HasDerivAt kz (kz' t) t) (hw : HasDerivAt w (w' t) t)
    (hw0 : w t ≠ 0) :
    HasDerivAt (flatGraphKillingCurrentCurve px py kx ky kz w)
      (flatGraphKillingCurrentCurveDerivative
        px py kx ky kz w px' py' kx' ky' kz' w' t) t := by
  have hq := (hpx.mul hkx).add (hpy.mul hky) |>.sub hkz
  have hq' : HasDerivAt (flatGraphKillingQCurve px py kx ky kz)
    (flatGraphKillingQCurveDerivative px py kx ky px' py' kx' ky' kz' t) t := by
    simpa only [flatGraphKillingQCurve, flatGraphKillingQ,
      flatGraphKillingQCurveDerivative, add_assoc] using hq
  have hfirstNumerator := hpx.mul hq'
  have hsecondNumerator := hpy.mul hq'
  have hfirst := (hw.mul hkx).sub (hfirstNumerator.div hw hw0)
  have hsecond := (hw.mul hky).sub (hsecondNumerator.div hw hw0)
  have hpair := hfirst.prodMk hsecond
  change HasDerivAt
    (fun x =>
      (w x * kx x - px x * flatGraphKillingQCurve px py kx ky kz x / w x,
        w x * ky x - py x * flatGraphKillingQCurve px py kx ky kz x / w x))
    (w' t * kx t + w t * kx' t -
        ((px' t * flatGraphKillingQCurve px py kx ky kz t +
              px t * flatGraphKillingQCurveDerivative px py kx ky px' py' kx' ky' kz' t) *
            w t - px t * flatGraphKillingQCurve px py kx ky kz t * w' t) / w t ^ 2,
      w' t * ky t + w t * ky' t -
        ((py' t * flatGraphKillingQCurve px py kx ky kz t +
              py t * flatGraphKillingQCurveDerivative px py kx ky px' py' kx' ky' kz' t) *
            w t - py t * flatGraphKillingQCurve px py kx ky kz t * w' t) / w t ^ 2)
    t
  exact hpair

/-- First coordinate of the curve-current derivative. -/
theorem hasDerivAt_flatGraphKillingCurrentCurve_fst
    (px py kx ky kz w px' py' kx' ky' kz' w' : ℝ → ℝ) (t : ℝ)
    (hpx : HasDerivAt px (px' t) t) (hpy : HasDerivAt py (py' t) t)
    (hkx : HasDerivAt kx (kx' t) t) (hky : HasDerivAt ky (ky' t) t)
    (hkz : HasDerivAt kz (kz' t) t) (hw : HasDerivAt w (w' t) t)
    (hw0 : w t ≠ 0) :
    HasDerivAt (fun s => (flatGraphKillingCurrentCurve px py kx ky kz w s).1)
      (flatGraphKillingCurrentCurveDerivative
        px py kx ky kz w px' py' kx' ky' kz' w' t).1 t := by
  have h := hasDerivAt_flatGraphKillingCurrentCurve px py kx ky kz w
    px' py' kx' ky' kz' w' t hpx hpy hkx hky hkz hw hw0
  simpa using h.hasFDerivAt.fst.hasDerivAt

/-- Second coordinate of the curve-current derivative. -/
theorem hasDerivAt_flatGraphKillingCurrentCurve_snd
    (px py kx ky kz w px' py' kx' ky' kz' w' : ℝ → ℝ) (t : ℝ)
    (hpx : HasDerivAt px (px' t) t) (hpy : HasDerivAt py (py' t) t)
    (hkx : HasDerivAt kx (kx' t) t) (hky : HasDerivAt ky (ky' t) t)
    (hkz : HasDerivAt kz (kz' t) t) (hw : HasDerivAt w (w' t) t)
    (hw0 : w t ≠ 0) :
    HasDerivAt (fun s => (flatGraphKillingCurrentCurve px py kx ky kz w s).2)
      (flatGraphKillingCurrentCurveDerivative
        px py kx ky kz w px' py' kx' ky' kz' w' t).2 t := by
  have h := hasDerivAt_flatGraphKillingCurrentCurve px py kx ky kz w
    px' py' kx' ky' kz' w' t hpx hpy hkx hky hkz hw hw0
  simpa using h.hasFDerivAt.snd.hasDerivAt


/-- The graph unit normal written with an explicit positive weight. -/
def flatGraphUnitNormalWithWeight (px py w : ℝ) : ℝ × ℝ × ℝ :=
  (-px / w, -py / w, 1 / w)

/-- The trace convention for mean curvature of a graph. It is `div(Df/W)`,
the sum of principal curvatures used in the article, rather than the averaged
scalar convention in `graphMeanCurvatureSource`. -/
def flatGraphMeanCurvatureTrace
    (px py fxx fxy fyy w : ℝ) : ℝ :=
  fxx / w + fyy / w -
    (px ^ 2 * fxx + 2 * px * py * fxy + py ^ 2 * fyy) / w ^ 3


theorem flatGraphUnitNormalWithWeight_unit
    (px py w : ℝ) (hw : w ^ 2 = 1 + px ^ 2 + py ^ 2)
    (hwpos : 0 < w) :
    dot3 (flatGraphUnitNormalWithWeight px py w)
      (flatGraphUnitNormalWithWeight px py w) = 1 := by
  simp [flatGraphUnitNormalWithWeight, dot3]
  field_simp [ne_of_gt hwpos]
  nlinarith [hw]


end Steklov.Realization.Analytic


