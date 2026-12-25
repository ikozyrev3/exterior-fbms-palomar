module

public import SteklovLean.Realization.Analytic.FlatGraphKillingDivergenceJet

@[expose] public section

/-! Exact conformal-Killing divergence law for a graph in a conformally
Euclidean three-dimensional chart. This is the algebraic transport layer
needed before specializing to the article's varying sphere-chart factor. -/

noncomputable section
namespace Steklov.Realization.Analytic
open SteklovLean.CatenoidHarmonicEndData (dot3)

/-- The Euclidean divergence jet of the graph flux current for an arbitrary
ambient vector field. `dv*X` and `dv*Y` are the total derivatives of that
field along the two graph coordinate directions. -/
def flatGraphGeneralKillingCurrentDivergenceJet
    (px py fxx fxy fyy vx vy vz dvxX dvxY dvyX dvyY dvzX dvzY w : ℝ) : ℝ :=
  let q := flatGraphKillingQ px py vx vy vz
  let wx := (px * fxx + py * fxy) / w
  let wy := (px * fxy + py * fyy) / w
  let qx := fxx * vx + px * dvxX + fxy * vy + py * dvyX - dvzX
  let qy := fxy * vx + px * dvxY + fyy * vy + py * dvyY - dvzY
  wx * vx + w * dvxX - fxx * q / w - px * qx / w + px * q * wx / w ^ 2 +
    wy * vy + w * dvyY - fyy * q / w - py * qy / w + py * q * wy / w ^ 2

/-- Tangential trace of the derivative of an ambient vector field along a
graph. The inverse induced metric is the explicit matrix already verified in
`FlatGraphKillingDivergenceJet`. -/
def flatGraphTangentialDerivativeTrace
    (px py dvxX dvxY dvyX dvyY dvzX dvzY w : ℝ) : ℝ :=
  ((1 + py ^ 2) * dot3 (dvxX, dvyX, dvzX) (1, 0, px) -
      px * py * dot3 (dvxX, dvyX, dvzX) (0, 1, py) -
      px * py * dot3 (dvxY, dvyY, dvzY) (1, 0, px) +
      (1 + px ^ 2) * dot3 (dvxY, dvyY, dvzY) (0, 1, py)) / w ^ 2

/-- For an arbitrary ambient vector field, Euclidean graph-current divergence
is area density times its tangential derivative trace plus the mean-curvature
pairing. -/
theorem flatGraphGeneralKillingCurrentDivergenceJet_eq_area_decomposition
    (px py fxx fxy fyy vx vy vz dvxX dvxY dvyX dvyY dvzX dvzY w : ℝ)
    (hw : w ^ 2 = 1 + px ^ 2 + py ^ 2) (hwpos : 0 < w) :
    flatGraphGeneralKillingCurrentDivergenceJet
        px py fxx fxy fyy vx vy vz dvxX dvxY dvyX dvyY dvzX dvzY w =
      w * (flatGraphMeanCurvatureTrace px py fxx fxy fyy w *
          dot3 (vx, vy, vz) (flatGraphUnitNormalWithWeight px py w) +
        flatGraphTangentialDerivativeTrace
          px py dvxX dvxY dvyX dvyY dvzX dvzY w) := by
  unfold flatGraphGeneralKillingCurrentDivergenceJet
    flatGraphTangentialDerivativeTrace flatGraphMeanCurvatureTrace
    flatGraphUnitNormalWithWeight flatGraphKillingQ dot3
  field_simp [ne_of_gt hwpos]
  have hw4 : w ^ 4 = (1 + px ^ 2 + py ^ 2) ^ 2 := by
    calc
      w ^ 4 = (w ^ 2) ^ 2 := by ring
      _ = (1 + px ^ 2 + py ^ 2) ^ 2 := by rw [hw]
  rw [hw4]
  rw [hw]
  ring

/-- The three tangential conformal-Killing equations imply that the trace of
the ambient derivative along the graph is `-2 V(u)`. These are restrictions
of `L_V (exp(2u)δ)=0` to the actual graph tangent plane. -/
theorem flatGraphTangentialDerivativeTrace_eq_neg_two_of_conformalKilling
    (px py ux uy uz vx vy vz dvxX dvxY dvyX dvyY dvzX dvzY w : ℝ)
    (hw : w ^ 2 = 1 + px ^ 2 + py ^ 2) (hwpos : 0 < w)
    (hxx : dot3 (dvxX, dvyX, dvzX) (1, 0, px) =
      -(vx * ux + vy * uy + vz * uz) * (1 + px ^ 2))
    (hyy : dot3 (dvxY, dvyY, dvzY) (0, 1, py) =
      -(vx * ux + vy * uy + vz * uz) * (1 + py ^ 2))
    (hxy : dot3 (dvxX, dvyX, dvzX) (0, 1, py) +
        dot3 (dvxY, dvyY, dvzY) (1, 0, px) =
      -2 * (vx * ux + vy * uy + vz * uz) * px * py) :
    flatGraphTangentialDerivativeTrace
        px py dvxX dvxY dvyX dvyY dvzX dvzY w =
      -2 * (vx * ux + vy * uy + vz * uz) := by
  unfold flatGraphTangentialDerivativeTrace
  rw [hxx, hyy]
  field_simp [ne_of_gt hwpos]
  rw [hw]
  linear_combination -px * py * hxy

/-- Conformal correction to the graph flux-current divergence. `rho=exp(2u)`
is the ambient metric density; `rhoX` and `rhoY` are its actual derivatives
along the graph, explicitly tied to the ambient gradient of `u`. -/
def flatGraphConformalWeightedCurrentDivergenceJet
    (rho rhoX rhoY px py fxx fxy fyy vx vy vz
      dvxX dvxY dvyX dvyY dvzX dvzY w : ℝ) : ℝ :=
  rho * flatGraphGeneralKillingCurrentDivergenceJet
      px py fxx fxy fyy vx vy vz dvxX dvxY dvyX dvyY dvzX dvzY w +
    rhoX * (w * vx - px * flatGraphKillingQ px py vx vy vz / w) +
    rhoY * (w * vy - py * flatGraphKillingQ px py vx vy vz / w)

/-- Exact conformal-Killing source law for the weighted current. The output
is `rho * W * H_conf * <V,N>`, with
`H_conf = H_euclidean - 2 N(u)`, the trace mean curvature under the ambient
metric `exp(2u)δ`. No constancy of the conformal factor is imposed. -/
theorem flatGraphConformalWeightedCurrentDivergenceJet_eq_area_source
    (rho rhoX rhoY px py fxx fxy fyy vx vy vz
      dvxX dvxY dvyX dvyY dvzX dvzY ux uy uz w : ℝ)
    (hrho : 0 < rho)
    (hw : w ^ 2 = 1 + px ^ 2 + py ^ 2) (hwpos : 0 < w)
    (hρx : rhoX = 2 * rho * (ux + px * uz))
    (hρy : rhoY = 2 * rho * (uy + py * uz))
    (hxx : dot3 (dvxX, dvyX, dvzX) (1, 0, px) =
      -(vx * ux + vy * uy + vz * uz) * (1 + px ^ 2))
    (hyy : dot3 (dvxY, dvyY, dvzY) (0, 1, py) =
      -(vx * ux + vy * uy + vz * uz) * (1 + py ^ 2))
    (hxy : dot3 (dvxX, dvyX, dvzX) (0, 1, py) +
        dot3 (dvxY, dvyY, dvzY) (1, 0, px) =
      -2 * (vx * ux + vy * uy + vz * uz) * px * py) :
    flatGraphConformalWeightedCurrentDivergenceJet
        rho rhoX rhoY px py fxx fxy fyy vx vy vz
        dvxX dvxY dvyX dvyY dvzX dvzY w =
      rho * w *
        (flatGraphMeanCurvatureTrace px py fxx fxy fyy w -
          2 * dot3 (flatGraphUnitNormalWithWeight px py w) (ux, uy, uz)) *
        dot3 (vx, vy, vz) (flatGraphUnitNormalWithWeight px py w) := by
  have hdecomp := flatGraphGeneralKillingCurrentDivergenceJet_eq_area_decomposition
    px py fxx fxy fyy vx vy vz dvxX dvxY dvyX dvyY dvzX dvzY w hw hwpos
  have htrace := flatGraphTangentialDerivativeTrace_eq_neg_two_of_conformalKilling
    px py ux uy uz vx vy vz dvxX dvxY dvyX dvyY dvzX dvzY w hw hwpos
    hxx hyy hxy
  have hweight :
      rhoX * (w * vx - px * flatGraphKillingQ px py vx vy vz / w) +
        rhoY * (w * vy - py * flatGraphKillingQ px py vx vy vz / w) =
      2 * rho * w *
        ((vx * ux + vy * uy + vz * uz) -
          dot3 (vx, vy, vz) (flatGraphUnitNormalWithWeight px py w) *
            dot3 (flatGraphUnitNormalWithWeight px py w) (ux, uy, uz)) := by
    rw [hρx, hρy]
    unfold flatGraphKillingQ flatGraphUnitNormalWithWeight dot3
    field_simp [ne_of_gt hwpos]
    rw [hw]
    ring
  rw [flatGraphConformalWeightedCurrentDivergenceJet, hdecomp, htrace]
  rw [add_assoc, hweight]
  unfold flatGraphUnitNormalWithWeight dot3
  ring

end Steklov.Realization.Analytic


