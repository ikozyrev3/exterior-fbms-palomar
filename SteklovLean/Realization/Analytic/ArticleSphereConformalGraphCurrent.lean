module

public import SteklovLean.Realization.Analytic.ArticleSphereConformalKillingJet
public import SteklovLean.Realization.Analytic.FlatGraphConformalKillingSource
public import SteklovLean.Realization.Analytic.FlatGraphKillingC2Adapter

@[expose] public section

/-! Actual coordinate divergence of the conformally weighted graph current.

The finite-jet identity is lifted to derivatives of a genuine planar current.
All first- and second-coordinate derivatives remain explicit `HasDerivAt`
inputs; the specialized source theorem then uses the exact Xi-chart
conformal-Killing identities. -/

noncomputable section
namespace Steklov.Realization.Analytic
open SteklovLean.CatenoidHarmonicEndData (dot3)
open Filter Topology

abbrev ArticleSphereGraphDomain := ℝ × ℝ

/-- The actual planar current obtained by multiplying the Euclidean graph
current by the Xi-chart area density. -/
def articleSphereConformalGraphCurrent
    (rho px py vx vy vz w : ArticleSphereGraphDomain → ℝ)
    (z : ArticleSphereGraphDomain) : ArticleSphereGraphDomain :=
  let q := flatGraphKillingQ (px z) (py z) (vx z) (vy z) (vz z)
  (rho z * (w z * vx z - px z * q / w z),
    rho z * (w z * vy z - py z * q / w z))

/-- Explicit coordinate derivatives for the graph, chart density, and
ambient chart field at one graph point. The mixed graph derivative is shared
between the two coordinate lines. -/
structure ArticleSphereConformalGraphCoordinateDerivatives
    (rho px py vx vy vz w : ArticleSphereGraphDomain → ℝ)
    (x y fxx fxy fyy rhoX rhoY
      dvxX dvxY dvyX dvyY dvzX dvzY : ℝ) : Prop where
  px_x : HasDerivAt (fun t => px (t, y)) fxx x
  py_x : HasDerivAt (fun t => py (t, y)) fxy x
  px_y : HasDerivAt (fun t => px (x, t)) fxy y
  py_y : HasDerivAt (fun t => py (x, t)) fyy y
  rho_x : HasDerivAt (fun t => rho (t, y)) rhoX x
  rho_y : HasDerivAt (fun t => rho (x, t)) rhoY y
  vx_x : HasDerivAt (fun t => vx (t, y)) dvxX x
  vx_y : HasDerivAt (fun t => vx (x, t)) dvxY y
  vy_x : HasDerivAt (fun t => vy (t, y)) dvyX x
  vy_y : HasDerivAt (fun t => vy (x, t)) dvyY y
  vz_x : HasDerivAt (fun t => vz (t, y)) dvzX x
  vz_y : HasDerivAt (fun t => vz (x, t)) dvzY y
  w_x : HasDerivAt (fun t => w (t, y))
    ((px (x, y) * fxx + py (x, y) * fxy) / w (x, y)) x
  w_y : HasDerivAt (fun t => w (x, t))
    ((px (x, y) * fxy + py (x, y) * fyy) / w (x, y)) y

/-- For a genuine current field, its coordinate divergence is exactly the
finite-jet expression used by the graph-current source law. This is proved
from the supplied actual one-variable derivatives, not from a formal
divergence definition. -/
theorem articleSphereConformalGraphCurrent_divergence_eq_jet
    (rho px py vx vy vz w : ArticleSphereGraphDomain → ℝ)
    (x y fxx fxy fyy rhoX rhoY
      dvxX dvxY dvyX dvyY dvzX dvzY : ℝ)
    (D : ArticleSphereConformalGraphCoordinateDerivatives
      rho px py vx vy vz w x y fxx fxy fyy rhoX rhoY
      dvxX dvxY dvyX dvyY dvzX dvzY)
    (hwpos : 0 < w (x, y)) :
    deriv (fun t => (articleSphereConformalGraphCurrent
      rho px py vx vy vz w (t, y)).1) x +
      deriv (fun t => (articleSphereConformalGraphCurrent
        rho px py vx vy vz w (x, t)).2) y =
      flatGraphConformalWeightedCurrentDivergenceJet
        (rho (x, y)) rhoX rhoY (px (x, y)) (py (x, y))
        fxx fxy fyy (vx (x, y)) (vy (x, y)) (vz (x, y))
        dvxX dvxY dvyX dvyY dvzX dvzY (w (x, y)) := by
  let pxX : ℝ → ℝ := fun t => px (t, y)
  let pyX : ℝ → ℝ := fun t => py (t, y)
  let vxX : ℝ → ℝ := fun t => vx (t, y)
  let vyX : ℝ → ℝ := fun t => vy (t, y)
  let vzX : ℝ → ℝ := fun t => vz (t, y)
  let wX : ℝ → ℝ := fun t => w (t, y)
  let pxY : ℝ → ℝ := fun t => px (x, t)
  let pyY : ℝ → ℝ := fun t => py (x, t)
  let vxY : ℝ → ℝ := fun t => vx (x, t)
  let vyY : ℝ → ℝ := fun t => vy (x, t)
  let vzY : ℝ → ℝ := fun t => vz (x, t)
  let wY : ℝ → ℝ := fun t => w (x, t)
  let pxX' : ℝ → ℝ := fun _ => fxx
  let pyX' : ℝ → ℝ := fun _ => fxy
  let vxX' : ℝ → ℝ := fun _ => dvxX
  let vyX' : ℝ → ℝ := fun _ => dvyX
  let vzX' : ℝ → ℝ := fun _ => dvzX
  let wX' : ℝ → ℝ := fun t =>
    (px (t, y) * fxx + py (t, y) * fxy) / w (t, y)
  let pxY' : ℝ → ℝ := fun _ => fxy
  let pyY' : ℝ → ℝ := fun _ => fyy
  let vxY' : ℝ → ℝ := fun _ => dvxY
  let vyY' : ℝ → ℝ := fun _ => dvyY
  let vzY' : ℝ → ℝ := fun _ => dvzY
  let wY' : ℝ → ℝ := fun t =>
    (px (x, t) * fxy + py (x, t) * fyy) / w (x, t)
  have hJx := hasDerivAt_flatGraphKillingCurrentCurve_fst
    pxX pyX vxX vyX vzX wX pxX' pyX' vxX' vyX' vzX' wX' x
    D.px_x D.py_x D.vx_x D.vy_x D.vz_x D.w_x (ne_of_gt hwpos)
  have hJy := hasDerivAt_flatGraphKillingCurrentCurve_snd
    pxY pyY vxY vyY vzY wY pxY' pyY' vxY' vyY' vzY' wY' y
    D.px_y D.py_y D.vx_y D.vy_y D.vz_y D.w_y (ne_of_gt hwpos)
  have hJx' : HasDerivAt
      (fun t => (articleSphereConformalGraphCurrent
        rho px py vx vy vz w (t, y)).1)
      (rhoX * (flatGraphKillingCurrentCurve pxX pyX vxX vyX vzX wX x).1 +
        rho (x, y) *
          (flatGraphKillingCurrentCurveDerivative
            pxX pyX vxX vyX vzX wX pxX' pyX' vxX' vyX' vzX' wX' x).1) x := by
    have h := D.rho_x.mul hJx
    have heq : (fun t => (articleSphereConformalGraphCurrent
        rho px py vx vy vz w (t, y)).1) = fun t =>
          rho (t, y) *
            (flatGraphKillingCurrentCurve pxX pyX vxX vyX vzX wX t).1 := by
      funext t
      rfl
    have hderiv := h.congr_deriv (by
      dsimp [flatGraphKillingCurrentCurveDerivative,
        flatGraphKillingQCurveDerivative, flatGraphKillingQCurve,
        pxX, pyX, vxX, vyX, vzX, wX, pxX', pyX', vxX', vyX', vzX', wX']
      )
    exact hderiv.congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun t => congrFun heq t))
  have hJy' : HasDerivAt
      (fun t => (articleSphereConformalGraphCurrent
        rho px py vx vy vz w (x, t)).2)
      (rhoY * (flatGraphKillingCurrentCurve pxY pyY vxY vyY vzY wY y).2 +
        rho (x, y) *
          (flatGraphKillingCurrentCurveDerivative
            pxY pyY vxY vyY vzY wY pxY' pyY' vxY' vyY' vzY' wY' y).2) y := by
    have h := D.rho_y.mul hJy
    have heq : (fun t => (articleSphereConformalGraphCurrent
        rho px py vx vy vz w (x, t)).2) = fun t =>
          rho (x, t) *
            (flatGraphKillingCurrentCurve pxY pyY vxY vyY vzY wY t).2 := by
      funext t
      rfl
    have hderiv := h.congr_deriv (by
      dsimp [flatGraphKillingCurrentCurveDerivative,
        flatGraphKillingQCurveDerivative, flatGraphKillingQCurve,
        pxY, pyY, vxY, vyY, vzY, wY, pxY', pyY', vxY', vyY', vzY', wY']
      )
    exact hderiv.congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun t => congrFun heq t))
  calc
    _ = rhoX * (flatGraphKillingCurrentCurve pxX pyX vxX vyX vzX wX x).1 +
          rho (x, y) *
            (flatGraphKillingCurrentCurveDerivative
              pxX pyX vxX vyX vzX wX pxX' pyX' vxX' vyX' vzX' wX' x).1 +
        rhoY * (flatGraphKillingCurrentCurve pxY pyY vxY vyY vzY wY y).2 +
          rho (x, y) *
            (flatGraphKillingCurrentCurveDerivative
              pxY pyY vxY vyY vzY wY pxY' pyY' vxY' vyY' vzY' wY' y).2 := by
        rw [hJx'.deriv, hJy'.deriv]
        ring
    _ = flatGraphConformalWeightedCurrentDivergenceJet
        (rho (x, y)) rhoX rhoY (px (x, y)) (py (x, y))
        fxx fxy fyy (vx (x, y)) (vy (x, y)) (vz (x, y))
        dvxX dvxY dvyX dvyY dvzX dvzY (w (x, y)) := by
      simp [flatGraphConformalWeightedCurrentDivergenceJet,
        flatGraphGeneralKillingCurrentDivergenceJet,
        flatGraphKillingCurrentCurve, flatGraphKillingCurrentCurveDerivative,
        flatGraphKillingQCurve, flatGraphKillingQCurveDerivative,
        flatGraphKillingQ, pxX, pyX, vxX, vyX, vzX, wX,
        pxY, pyY, vxY, vyY, vzY, wY,
        pxX', pyX', vxX', vyX', vzX', wX',
        pxY', pyY', vxY', vyY', vzY', wY']
      field_simp [ne_of_gt hwpos]
      ring

/-- If the explicit chart-density derivatives and conformal-Killing tangent
identities hold for the supplied actual coordinate derivatives, the genuine
weighted-current divergence equals the geometric conformal source. -/
theorem flatGraphConformalGraphCurrent_divergence_eq_source_of_coordinateDerivatives
    (rho px py vx vy vz w : ArticleSphereGraphDomain → ℝ)
    (x y fxx fxy fyy rhoX rhoY ux uy uz : ℝ)
    (dvxX dvxY dvyX dvyY dvzX dvzY : ℝ)
    (D : ArticleSphereConformalGraphCoordinateDerivatives
      rho px py vx vy vz w x y fxx fxy fyy rhoX rhoY
      dvxX dvxY dvyX dvyY dvzX dvzY)
    (hrho : 0 < rho (x, y))
    (hw : w (x, y) ^ 2 = 1 + px (x, y) ^ 2 + py (x, y) ^ 2)
    (hwpos : 0 < w (x, y))
    (hρx : rhoX = 2 * rho (x, y) * (ux + px (x, y) * uz))
    (hρy : rhoY = 2 * rho (x, y) * (uy + py (x, y) * uz))
    (hxx : dot3 (dvxX, dvyX, dvzX) (1, 0, px (x, y)) =
      -(vx (x, y) * ux + vy (x, y) * uy + vz (x, y) * uz) *
        (1 + px (x, y) ^ 2))
    (hyy : dot3 (dvxY, dvyY, dvzY) (0, 1, py (x, y)) =
      -(vx (x, y) * ux + vy (x, y) * uy + vz (x, y) * uz) *
        (1 + py (x, y) ^ 2))
    (hxy : dot3 (dvxX, dvyX, dvzX) (0, 1, py (x, y)) +
        dot3 (dvxY, dvyY, dvzY) (1, 0, px (x, y)) =
      -2 * (vx (x, y) * ux + vy (x, y) * uy + vz (x, y) * uz) *
        px (x, y) * py (x, y)) :
    deriv (fun t => (articleSphereConformalGraphCurrent
      rho px py vx vy vz w (t, y)).1) x +
      deriv (fun t => (articleSphereConformalGraphCurrent
        rho px py vx vy vz w (x, t)).2) y =
      rho (x, y) * w (x, y) *
        (flatGraphMeanCurvatureTrace (px (x, y)) (py (x, y)) fxx fxy fyy
          (w (x, y)) -
          2 * dot3 (flatGraphUnitNormalWithWeight (px (x, y)) (py (x, y))
            (w (x, y))) (ux, uy, uz)) *
        dot3 (vx (x, y), vy (x, y), vz (x, y))
          (flatGraphUnitNormalWithWeight (px (x, y)) (py (x, y))
            (w (x, y))) := by
  rw [articleSphereConformalGraphCurrent_divergence_eq_jet
    rho px py vx vy vz w x y fxx fxy fyy rhoX rhoY
    dvxX dvxY dvyX dvyY dvzX dvzY D hwpos]
  exact flatGraphConformalWeightedCurrentDivergenceJet_eq_area_source
    (rho (x, y)) rhoX rhoY (px (x, y)) (py (x, y)) fxx fxy fyy
    (vx (x, y)) (vy (x, y)) (vz (x, y))
    dvxX dvxY dvyX dvyY dvzX dvzY ux uy uz (w (x, y))
    hrho hw hwpos hρx hρy hxx hyy hxy

/-- Xi-chart density along a graph. -/
def articleSphereGraphChartDensity
    (f : ArticleSphereGraphDomain → ℝ) (z : ArticleSphereGraphDomain) : ℝ :=
  articleSphereConformalDensityCoord z.1 z.2 (f z)

/-- Xi-chart pullback of an arbitrary ambient axial rotation along a graph. -/
def articleSphereGraphChartAxisRotation
    (a₀ a₁ a₂ : ℝ) (f : ArticleSphereGraphDomain → ℝ)
    (z : ArticleSphereGraphDomain) : ℝ × ℝ × ℝ :=
  articleSphereAxisRotationPullbackCoord a₀ a₁ a₂ z.1 z.2 (f z)

def articleSphereGraphChartAxisRotationX
    (a₀ a₁ a₂ : ℝ) (f : ArticleSphereGraphDomain → ℝ)
    (z : ArticleSphereGraphDomain) : ℝ :=
  (articleSphereGraphChartAxisRotation a₀ a₁ a₂ f z).1

def articleSphereGraphChartAxisRotationY
    (a₀ a₁ a₂ : ℝ) (f : ArticleSphereGraphDomain → ℝ)
    (z : ArticleSphereGraphDomain) : ℝ :=
  (articleSphereGraphChartAxisRotation a₀ a₁ a₂ f z).2.1

def articleSphereGraphChartAxisRotationZ
    (a₀ a₁ a₂ : ℝ) (f : ArticleSphereGraphDomain → ℝ)
    (z : ArticleSphereGraphDomain) : ℝ :=
  (articleSphereGraphChartAxisRotation a₀ a₁ a₂ f z).2.2

def articleSphereGraphChartSlopeX
    (f : ArticleSphereGraphDomain → ℝ) : ArticleSphereGraphDomain → ℝ :=
  flatGraphHeightPx f

def articleSphereGraphChartSlopeY
    (f : ArticleSphereGraphDomain → ℝ) : ArticleSphereGraphDomain → ℝ :=
  flatGraphHeightPy f

def articleSphereGraphChartAreaWeight
    (f : ArticleSphereGraphDomain → ℝ) : ArticleSphereGraphDomain → ℝ :=
  flatGraphKillingHeightW f

/-- The graph-tangent directional derivative of the pulled-back rotation
polynomial in the first base coordinate. -/
def articleSphereGraphChartAxisRotationTangentX
    (a₀ a₁ a₂ : ℝ) (f : ArticleSphereGraphDomain → ℝ)
    (z : ArticleSphereGraphDomain) : ℝ × ℝ × ℝ :=
  articleSphereAxisRotationPullbackCoordDirectionalDerivative
    a₀ a₁ a₂ z.1 z.2 (f z) 1 0 (flatGraphHeightPx f z)

/-- The graph-tangent directional derivative of the pulled-back rotation
polynomial in the second base coordinate. -/
def articleSphereGraphChartAxisRotationTangentY
    (a₀ a₁ a₂ : ℝ) (f : ArticleSphereGraphDomain → ℝ)
    (z : ArticleSphereGraphDomain) : ℝ × ℝ × ℝ :=
  articleSphereAxisRotationPullbackCoordDirectionalDerivative
    a₀ a₁ a₂ z.1 z.2 (f z) 0 1 (flatGraphHeightPy f z)

/-- Componentwise compatibility of the named actual coordinate derivatives
with the Xi chart's explicit density and pullback-polynomial derivatives. -/
structure ArticleSphereConformalGraphChartDerivativeFormulas
    (a₀ a₁ a₂ : ℝ) (f : ArticleSphereGraphDomain → ℝ)
    (x y rhoX rhoY dvxX dvxY dvyX dvyY dvzX dvzY : ℝ) : Prop where
  rhoX_eq : rhoX = articleSphereConformalDensityGraphXDerivative
    x y (f (x, y)) (flatGraphHeightPx f (x, y))
  rhoY_eq : rhoY = articleSphereConformalDensityGraphYDerivative
    x y (f (x, y)) (flatGraphHeightPy f (x, y))
  dvxX_eq : dvxX =
    (articleSphereGraphChartAxisRotationTangentX a₀ a₁ a₂ f (x, y)).1
  dvyX_eq : dvyX =
    (articleSphereGraphChartAxisRotationTangentX a₀ a₁ a₂ f (x, y)).2.1
  dvzX_eq : dvzX =
    (articleSphereGraphChartAxisRotationTangentX a₀ a₁ a₂ f (x, y)).2.2
  dvxY_eq : dvxY =
    (articleSphereGraphChartAxisRotationTangentY a₀ a₁ a₂ f (x, y)).1
  dvyY_eq : dvyY =
    (articleSphereGraphChartAxisRotationTangentY a₀ a₁ a₂ f (x, y)).2.1
  dvzY_eq : dvzY =
    (articleSphereGraphChartAxisRotationTangentY a₀ a₁ a₂ f (x, y)).2.2

/-- Actual divergence of the Xi chart-current, reduced to the exact
conformal mean-curvature source. The derivative carrier and chart data are
the actual graph coordinate functions; `D` records only their one-variable
derivatives, and `C` identifies those derivative values with the explicit
Xi formulas. -/
theorem articleSphereGraphChartCurrent_divergence_eq_source
    (a₀ a₁ a₂ : ℝ) (f : ArticleSphereGraphDomain → ℝ)
    (x y fxx fxy fyy rhoX rhoY
      dvxX dvxY dvyX dvyY dvzX dvzY : ℝ)
    (hD : articleSphereDenominatorCoord x y (f (x, y)) ≠ 0)
    (D : ArticleSphereConformalGraphCoordinateDerivatives
      (articleSphereGraphChartDensity f)
      (articleSphereGraphChartSlopeX f) (articleSphereGraphChartSlopeY f)
      (articleSphereGraphChartAxisRotationX a₀ a₁ a₂ f)
      (articleSphereGraphChartAxisRotationY a₀ a₁ a₂ f)
      (articleSphereGraphChartAxisRotationZ a₀ a₁ a₂ f)
      (articleSphereGraphChartAreaWeight f)
      x y fxx fxy fyy rhoX rhoY dvxX dvxY dvyX dvyY dvzX dvzY)
    (C : ArticleSphereConformalGraphChartDerivativeFormulas
      a₀ a₁ a₂ f x y rhoX rhoY dvxX dvxY dvyX dvyY dvzX dvzY) :
    deriv (fun t => (articleSphereConformalGraphCurrent
      (articleSphereGraphChartDensity f)
      (articleSphereGraphChartSlopeX f) (articleSphereGraphChartSlopeY f)
      (articleSphereGraphChartAxisRotationX a₀ a₁ a₂ f)
      (articleSphereGraphChartAxisRotationY a₀ a₁ a₂ f)
      (articleSphereGraphChartAxisRotationZ a₀ a₁ a₂ f)
      (articleSphereGraphChartAreaWeight f) (t, y)).1) x +
      deriv (fun t => (articleSphereConformalGraphCurrent
        (articleSphereGraphChartDensity f)
        (articleSphereGraphChartSlopeX f) (articleSphereGraphChartSlopeY f)
        (articleSphereGraphChartAxisRotationX a₀ a₁ a₂ f)
        (articleSphereGraphChartAxisRotationY a₀ a₁ a₂ f)
        (articleSphereGraphChartAxisRotationZ a₀ a₁ a₂ f)
        (articleSphereGraphChartAreaWeight f) (x, t)).2) y =
      articleSphereGraphChartDensity f (x, y) *
        articleSphereGraphChartAreaWeight f (x, y) *
          (flatGraphMeanCurvatureTrace
              (flatGraphHeightPx f (x, y)) (flatGraphHeightPy f (x, y))
              fxx fxy fyy (articleSphereGraphChartAreaWeight f (x, y)) -
            2 * dot3 (flatGraphUnitNormalWithWeight
              (flatGraphHeightPx f (x, y)) (flatGraphHeightPy f (x, y))
              (articleSphereGraphChartAreaWeight f (x, y)))
              (articleSphereConformalPotentialGradientCoord
                x y (f (x, y)))) *
          dot3 (articleSphereGraphChartAxisRotation a₀ a₁ a₂ f (x, y))
            (flatGraphUnitNormalWithWeight
              (flatGraphHeightPx f (x, y)) (flatGraphHeightPy f (x, y))
              (articleSphereGraphChartAreaWeight f (x, y))) := by
  let px := flatGraphHeightPx f (x, y)
  let py := flatGraphHeightPy f (x, y)
  let z := f (x, y)
  let V := articleSphereAxisRotationPullbackCoord a₀ a₁ a₂ x y z
  let U := articleSphereConformalPotentialGradientCoord x y z
  have hρpos : 0 < articleSphereGraphChartDensity f (x, y) := by
    unfold articleSphereGraphChartDensity
    unfold articleSphereConformalDensityCoord
    positivity
  have hwSq : (articleSphereGraphChartAreaWeight f (x, y)) ^ 2 =
      1 + px ^ 2 + py ^ 2 := by
    simpa [articleSphereGraphChartAreaWeight, flatGraphKillingHeightW, px, py] using
      flatGraphW_sq (px, py)
  have hwpos : 0 < articleSphereGraphChartAreaWeight f (x, y) := by
    exact flatGraphW_pos (px, py)
  have hρx : rhoX = 2 * articleSphereGraphChartDensity f (x, y) *
      (U.1 + px * U.2.2) := by
    rw [C.rhoX_eq]
    exact (articleSphereConformalDensityGraphDerivatives_eq_potential
      x y z px py hD).1
  have hρy : rhoY = 2 * articleSphereGraphChartDensity f (x, y) *
      (U.2.1 + py * U.2.2) := by
    rw [C.rhoY_eq]
    exact (articleSphereConformalDensityGraphDerivatives_eq_potential
      x y z px py hD).2
  have hVpot : dot3 V U = -(a₂ * y - a₁ * z) / 2 :=
    articleSphereAxisRotationPullbackCoord_dot_potentialGradient
      a₀ a₁ a₂ x y z hD
  have hdiag := articleSphereAxisRotationPullbackCoord_graph_diagonal_CK
    a₀ a₁ a₂ x y z px py
  have hmixed := articleSphereAxisRotationPullbackCoord_graph_mixed_CK
    a₀ a₁ a₂ x y z px py
  have hxx : dot3 (dvxX, dvyX, dvzX) (1, 0, px) =
      -(V.1 * U.1 + V.2.1 * U.2.1 + V.2.2 * U.2.2) * (1 + px ^ 2) := by
    rw [C.dvxX_eq, C.dvyX_eq, C.dvzX_eq]
    calc
      _ = dot3 (articleSphereAxisRotationPullbackCoordDirectionalDerivative
          a₀ a₁ a₂ x y z 1 0 px) (1, 0, px) := rfl
      _ = (a₂ * y - a₁ * z) / 2 * (1 + px ^ 2) := hdiag.1
      _ = -(dot3 V U) * (1 + px ^ 2) := by rw [hVpot]; ring
      _ = _ := by simp [V, U, dot3]
  have hyy : dot3 (dvxY, dvyY, dvzY) (0, 1, py) =
      -(V.1 * U.1 + V.2.1 * U.2.1 + V.2.2 * U.2.2) * (1 + py ^ 2) := by
    rw [C.dvxY_eq, C.dvyY_eq, C.dvzY_eq]
    calc
      _ = dot3 (articleSphereAxisRotationPullbackCoordDirectionalDerivative
          a₀ a₁ a₂ x y z 0 1 py) (0, 1, py) := rfl
      _ = (a₂ * y - a₁ * z) / 2 * (1 + py ^ 2) := hdiag.2
      _ = -(dot3 V U) * (1 + py ^ 2) := by rw [hVpot]; ring
      _ = _ := by simp [V, U, dot3]
  have hxy : dot3 (dvxX, dvyX, dvzX) (0, 1, py) +
        dot3 (dvxY, dvyY, dvzY) (1, 0, px) =
      -2 * (V.1 * U.1 + V.2.1 * U.2.1 + V.2.2 * U.2.2) * px * py := by
    rw [C.dvxX_eq, C.dvyX_eq, C.dvzX_eq,
      C.dvxY_eq, C.dvyY_eq, C.dvzY_eq]
    calc
      _ = dot3 (articleSphereAxisRotationPullbackCoordDirectionalDerivative
          a₀ a₁ a₂ x y z 1 0 px) (0, 1, py) +
          dot3 (articleSphereAxisRotationPullbackCoordDirectionalDerivative
            a₀ a₁ a₂ x y z 0 1 py) (1, 0, px) := rfl
      _ = (a₂ * y - a₁ * z) * px * py := hmixed
      _ = -2 * (dot3 V U) * px * py := by rw [hVpot]; ring
      _ = _ := by simp [V, U, dot3]
  simpa [articleSphereGraphChartDensity, articleSphereGraphChartAreaWeight,
      articleSphereGraphChartSlopeX, articleSphereGraphChartSlopeY,
      articleSphereGraphChartAxisRotation, articleSphereGraphChartAxisRotationX,
      articleSphereGraphChartAxisRotationY, articleSphereGraphChartAxisRotationZ,
      px, py, z, V, U, dot3] using
    flatGraphConformalGraphCurrent_divergence_eq_source_of_coordinateDerivatives
      (articleSphereGraphChartDensity f)
      (articleSphereGraphChartSlopeX f) (articleSphereGraphChartSlopeY f)
      (articleSphereGraphChartAxisRotationX a₀ a₁ a₂ f)
      (articleSphereGraphChartAxisRotationY a₀ a₁ a₂ f)
      (articleSphereGraphChartAxisRotationZ a₀ a₁ a₂ f)
      (articleSphereGraphChartAreaWeight f)
      x y fxx fxy fyy rhoX rhoY
      (articleSphereConformalPotentialGradientCoord x y z).1
      (articleSphereConformalPotentialGradientCoord x y z).2.1
      (articleSphereConformalPotentialGradientCoord x y z).2.2
      dvxX dvxY dvyX dvyY dvzX dvzY
      D hρpos hwSq hwpos hρx hρy hxx hyy hxy

/-- Chain rule for the polynomial Xi pullback along any differentiable curve
in the chart. The three coordinate curves need only have the stated genuine
derivatives at the evaluation point. -/
theorem hasDerivAt_articleSphereAxisRotationPullbackCoord_of_curve
    (a₀ a₁ a₂ : ℝ) (X Y Z : ℝ → ℝ) (dx dy dz t : ℝ)
    (hX : HasDerivAt X dx t) (hY : HasDerivAt Y dy t)
    (hZ : HasDerivAt Z dz t) :
    HasDerivAt
      (fun s => articleSphereAxisRotationPullbackCoord a₀ a₁ a₂
        (X s) (Y s) (Z s))
      (articleSphereAxisRotationPullbackCoordDirectionalDerivative
        a₀ a₁ a₂ (X t) (Y t) (Z t) dx dy dz) t := by
  have hXY := hX.mul hY
  have hXZ := hX.mul hZ
  have hYZ := hY.mul hZ
  have hXX : HasDerivAt (fun s => X s ^ 2) (2 * X t * dx) t := by
    exact (hX.pow 2).congr_deriv (by norm_num [pow_one])
  have hYY : HasDerivAt (fun s => Y s ^ 2) (2 * Y t * dy) t := by
    exact (hY.pow 2).congr_deriv (by norm_num [pow_one])
  have hZZ : HasDerivAt (fun s => Z s ^ 2) (2 * Z t * dz) t := by
    exact (hZ.pow 2).congr_deriv (by norm_num [pow_one])
  have hVx : HasDerivAt
      (fun s => -a₁ * X s * Z s / 2 + a₂ * X s * Y s / 2)
      (articleSphereAxisRotationPullbackCoordDirectionalDerivative
        a₀ a₁ a₂ (X t) (Y t) (Z t) dx dy dz).1 t := by
    have h := (hXZ.const_mul (-a₁ / 2)).add (hXY.const_mul (a₂ / 2))
    have heq : (fun s => -a₁ * X s * Z s / 2 + a₂ * X s * Y s / 2) =ᶠ[𝓝 t]
        (fun s => (-a₁ / 2) * (X s * Z s) + (a₂ / 2) * (X s * Y s)) := by
      filter_upwards [] with s
      ring
    exact (h.congr_of_eventuallyEq heq).congr_deriv (by
      dsimp [articleSphereAxisRotationPullbackCoordDirectionalDerivative]
      ring)
  have hqY : HasDerivAt
      (fun s => (Y s ^ 2 - X s ^ 2 - Z s ^ 2) / 4)
      ((dy * Y t - dx * X t - dz * Z t) / 2) t := by
    have h := ((hYY.sub hXX).sub hZZ).div_const 4
    have hderiv :
        (2 * Y t * dy - 2 * X t * dx - 2 * Z t * dz) / 4 =
          (dy * Y t - dx * X t - dz * Z t) / 2 := by ring
    exact h.congr_deriv hderiv
  have hVy : HasDerivAt
      (fun s => a₂ * (1 + (Y s ^ 2 - X s ^ 2 - Z s ^ 2) / 4) -
        a₀ * Z s - a₁ * Y s * Z s / 2)
      (articleSphereAxisRotationPullbackCoordDirectionalDerivative
        a₀ a₁ a₂ (X t) (Y t) (Z t) dx dy dz).2.1 t := by
    have hmain := (hasDerivAt_const t a₂).add (hqY.const_mul a₂)
    have hmainEq : (fun s => a₂ * (1 + (Y s ^ 2 - X s ^ 2 - Z s ^ 2) / 4)) =ᶠ[𝓝 t]
        (fun s => a₂ + a₂ * ((Y s ^ 2 - X s ^ 2 - Z s ^ 2) / 4)) := by
      filter_upwards [] with s
      ring
    have hmain' := hmain.congr_of_eventuallyEq hmainEq
    have hsum := (hmain'.sub (hZ.const_mul a₀)).sub (hYZ.const_mul (a₁ / 2))
    have hsumEq : (fun s => a₂ * (1 + (Y s ^ 2 - X s ^ 2 - Z s ^ 2) / 4) -
        a₀ * Z s - a₁ * Y s * Z s / 2) =ᶠ[𝓝 t]
        ((fun s => a₂ * (1 + (Y s ^ 2 - X s ^ 2 - Z s ^ 2) / 4) - a₀ * Z s) -
          fun s => a₁ / 2 * (Y s * Z s)) := by
      filter_upwards [] with s
      dsimp
      ring
    exact (hsum.congr_of_eventuallyEq hsumEq).congr_deriv (by
      dsimp [articleSphereAxisRotationPullbackCoordDirectionalDerivative]
      ring)
  have hqZ : HasDerivAt
      (fun s => (Z s ^ 2 - X s ^ 2 - Y s ^ 2) / 4)
      ((dz * Z t - dx * X t - dy * Y t) / 2) t := by
    have h := ((hZZ.sub hXX).sub hYY).div_const 4
    have hderiv :
        (2 * Z t * dz - 2 * X t * dx - 2 * Y t * dy) / 4 =
          (dz * Z t - dx * X t - dy * Y t) / 2 := by ring
    exact h.congr_deriv hderiv
  have hVz : HasDerivAt
      (fun s => a₀ * Y s - a₁ * (1 + (Z s ^ 2 - X s ^ 2 - Y s ^ 2) / 4) +
        a₂ * Y s * Z s / 2)
      (articleSphereAxisRotationPullbackCoordDirectionalDerivative
        a₀ a₁ a₂ (X t) (Y t) (Z t) dx dy dz).2.2 t := by
    have hmain := ((hY.const_mul a₀).sub (hasDerivAt_const t a₁)).add
      (hqZ.const_mul (-a₁))
    have hmainEq : (fun s => a₀ * Y s - a₁ * (1 +
        (Z s ^ 2 - X s ^ 2 - Y s ^ 2) / 4)) =ᶠ[𝓝 t]
        ((fun s => a₀ * Y s - a₁) +
          fun s => -a₁ * ((Z s ^ 2 - X s ^ 2 - Y s ^ 2) / 4)) := by
      filter_upwards [] with s
      dsimp
      ring
    have hmain' := hmain.congr_of_eventuallyEq hmainEq
    have hsum := hmain'.add (hYZ.const_mul (a₂ / 2))
    have hsumEq : (fun s => a₀ * Y s - a₁ * (1 +
        (Z s ^ 2 - X s ^ 2 - Y s ^ 2) / 4) + a₂ * Y s * Z s / 2) =ᶠ[𝓝 t]
        ((fun s => a₀ * Y s - a₁ * (1 +
          (Z s ^ 2 - X s ^ 2 - Y s ^ 2) / 4)) +
          fun s => a₂ / 2 * (Y s * Z s)) := by
      filter_upwards [] with s
      dsimp
      ring
    exact (hsum.congr_of_eventuallyEq hsumEq).congr_deriv (by
      dsimp [articleSphereAxisRotationPullbackCoordDirectionalDerivative]
      ring)
  simpa [articleSphereAxisRotationPullbackCoord] using hVx.prodMk (hVy.prodMk hVz)

/-- Actual derivative of the Xi rotation field along the first coordinate of
a `C²` graph. -/
theorem hasDerivAt_articleSphereGraphChartAxisRotation_x
    (a₀ a₁ a₂ : ℝ) (f : ArticleSphereGraphDomain → ℝ) (x y : ℝ)
    (hf : ContDiffAt ℝ 2 f (x, y)) :
    HasDerivAt (fun t => articleSphereGraphChartAxisRotation a₀ a₁ a₂ f (t, y))
      (articleSphereGraphChartAxisRotationTangentX a₀ a₁ a₂ f (x, y)) x := by
  have hX : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have hY : HasDerivAt (fun _ : ℝ => y) 0 x := hasDerivAt_const x y
  have hZ := flatGraphHeight_hasDerivAt_x f x y hf
  simpa [articleSphereGraphChartAxisRotation, articleSphereGraphChartAxisRotationTangentX,
    Function.id_def] using
    hasDerivAt_articleSphereAxisRotationPullbackCoord_of_curve
      a₀ a₁ a₂ (fun t => t) (fun _ => y) (fun t => f (t, y)) 1 0
      (flatGraphHeightPx f (x, y)) x hX hY hZ

/-- Actual derivative of the Xi rotation field along the second coordinate
of a `C²` graph. -/
theorem hasDerivAt_articleSphereGraphChartAxisRotation_y
    (a₀ a₁ a₂ : ℝ) (f : ArticleSphereGraphDomain → ℝ) (x y : ℝ)
    (hf : ContDiffAt ℝ 2 f (x, y)) :
    HasDerivAt (fun t => articleSphereGraphChartAxisRotation a₀ a₁ a₂ f (x, t))
      (articleSphereGraphChartAxisRotationTangentY a₀ a₁ a₂ f (x, y)) y := by
  have hX : HasDerivAt (fun _ : ℝ => x) 0 y := hasDerivAt_const y x
  have hY : HasDerivAt (fun t : ℝ => t) 1 y := hasDerivAt_id y
  have hZ := flatGraphHeight_hasDerivAt_y f x y hf
  simpa [articleSphereGraphChartAxisRotation, articleSphereGraphChartAxisRotationTangentY,
    Function.id_def] using
    hasDerivAt_articleSphereAxisRotationPullbackCoord_of_curve
      a₀ a₁ a₂ (fun _ => x) (fun t => t) (fun t => f (x, t)) 0 1
      (flatGraphHeightPy f (x, y)) y hX hY hZ

/-- The denominator of the pinned Xi chart differentiates along any curve
by its explicit quadratic directional derivative. -/
theorem hasDerivAt_articleSphereDenominatorCoord_of_curve
    (X Y Z : ℝ → ℝ) (dx dy dz t : ℝ)
    (hX : HasDerivAt X dx t) (hY : HasDerivAt Y dy t)
    (hZ : HasDerivAt Z dz t) :
    HasDerivAt (fun s => articleSphereDenominatorCoord (X s) (Y s) (Z s))
      (-dx + (X t * dx + Y t * dy + Z t * dz) / 2) t := by
  have hX2 : HasDerivAt (fun s => X s ^ 2) (2 * X t * dx) t := by
    exact (hX.pow 2).congr_deriv (by norm_num [pow_one])
  have hY2 : HasDerivAt (fun s => Y s ^ 2) (2 * Y t * dy) t := by
    exact (hY.pow 2).congr_deriv (by norm_num [pow_one])
  have hZ2 : HasDerivAt (fun s => Z s ^ 2) (2 * Z t * dz) t := by
    exact (hZ.pow 2).congr_deriv (by norm_num [pow_one])
  have hsum := ((hX2.add hY2).add hZ2).div_const 4
  have hbase := (hasDerivAt_const t (1 : ℝ)).sub hX
  have h := hbase.add hsum
  have hfun : (fun s => articleSphereDenominatorCoord (X s) (Y s) (Z s)) =ᶠ[𝓝 t]
      (fun s => 1 - X s + (X s ^ 2 + Y s ^ 2 + Z s ^ 2) / 4) := by
    filter_upwards [] with s
    rfl
  exact (h.congr_of_eventuallyEq hfun).congr_deriv (by ring)

/-- Actual derivative of the Xi conformal density along a differentiable
chart curve. The nonzero denominator is the sole domain condition. -/
theorem hasDerivAt_articleSphereConformalDensityCoord_of_curve
    (X Y Z : ℝ → ℝ) (dx dy dz t : ℝ)
    (hX : HasDerivAt X dx t) (hY : HasDerivAt Y dy t)
    (hZ : HasDerivAt Z dz t)
    (hD : articleSphereDenominatorCoord (X t) (Y t) (Z t) ≠ 0) :
    HasDerivAt
      (fun s => articleSphereConformalDensityCoord (X s) (Y s) (Z s))
      (-2 * (-dx + (X t * dx + Y t * dy + Z t * dz) / 2) /
        articleSphereDenominatorCoord (X t) (Y t) (Z t) ^ 3) t := by
  have hden := hasDerivAt_articleSphereDenominatorCoord_of_curve
    X Y Z dx dy dz t hX hY hZ
  have hinv := hden.inv hD
  have hpow := hinv.pow 2
  have hfun : (fun s => articleSphereConformalDensityCoord (X s) (Y s) (Z s)) =ᶠ[𝓝 t]
      (fun s => (articleSphereDenominatorCoord (X s) (Y s) (Z s))⁻¹ ^ 2) := by
    filter_upwards [] with s
    rfl
  have h := hpow.congr_of_eventuallyEq hfun
  exact h.congr_deriv (by
    dsimp [articleSphereConformalDensityCoord]
    field_simp [hD])

/-- The actual Xi density derivative along a `C²` graph in the first base
coordinate. -/
theorem hasDerivAt_articleSphereGraphChartDensity_x
    (f : ArticleSphereGraphDomain → ℝ) (x y : ℝ)
    (hf : ContDiffAt ℝ 2 f (x, y))
    (hD : articleSphereDenominatorCoord x y (f (x, y)) ≠ 0) :
    HasDerivAt (fun t => articleSphereGraphChartDensity f (t, y))
      (articleSphereConformalDensityGraphXDerivative
        x y (f (x, y)) (flatGraphHeightPx f (x, y))) x := by
  have hX : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have hY : HasDerivAt (fun _ : ℝ => y) 0 x := hasDerivAt_const x y
  have hZ := flatGraphHeight_hasDerivAt_x f x y hf
  have h := hasDerivAt_articleSphereConformalDensityCoord_of_curve
    (fun t => t) (fun _ => y) (fun t => f (t, y)) 1 0
    (flatGraphHeightPx f (x, y)) x hX hY hZ hD
  have hderiv :
      -2 * (-1 + (x * 1 + y * 0 + f (x, y) * flatGraphHeightPx f (x, y)) / 2) /
          articleSphereDenominatorCoord x y (f (x, y)) ^ 3 =
        articleSphereConformalDensityGraphXDerivative
          x y (f (x, y)) (flatGraphHeightPx f (x, y)) := by
    unfold articleSphereConformalDensityGraphXDerivative articleSphereDenominatorCoord
    ring
  have h' := h.congr_deriv hderiv
  simpa [articleSphereGraphChartDensity] using h'

/-- The actual Xi density derivative along a `C²` graph in the second base
coordinate. -/
theorem hasDerivAt_articleSphereGraphChartDensity_y
    (f : ArticleSphereGraphDomain → ℝ) (x y : ℝ)
    (hf : ContDiffAt ℝ 2 f (x, y))
    (hD : articleSphereDenominatorCoord x y (f (x, y)) ≠ 0) :
    HasDerivAt (fun t => articleSphereGraphChartDensity f (x, t))
      (articleSphereConformalDensityGraphYDerivative
        x y (f (x, y)) (flatGraphHeightPy f (x, y))) y := by
  have hX : HasDerivAt (fun _ : ℝ => x) 0 y := hasDerivAt_const y x
  have hY : HasDerivAt (fun t : ℝ => t) 1 y := hasDerivAt_id y
  have hZ := flatGraphHeight_hasDerivAt_y f x y hf
  have h := hasDerivAt_articleSphereConformalDensityCoord_of_curve
    (fun _ => x) (fun t => t) (fun t => f (x, t)) 0 1
    (flatGraphHeightPy f (x, y)) y hX hY hZ hD
  have hderiv :
      -2 * (-0 + (x * 0 + y * 1 + f (x, y) * flatGraphHeightPy f (x, y)) / 2) /
          articleSphereDenominatorCoord x y (f (x, y)) ^ 3 =
        articleSphereConformalDensityGraphYDerivative
          x y (f (x, y)) (flatGraphHeightPy f (x, y)) := by
    unfold articleSphereConformalDensityGraphYDerivative articleSphereDenominatorCoord
    ring
  have h' := h.congr_deriv hderiv
  simpa [articleSphereGraphChartDensity] using h'

/-- A `C²` graph supplies all coordinate derivatives of the actual
Xi-weighted current data: graph slopes and area weight, chart density, and
the arbitrary-axis pullback field. -/
theorem articleSphereConformalGraphCoordinateDerivatives_of_c2
    (a₀ a₁ a₂ : ℝ) (f : ArticleSphereGraphDomain → ℝ) (x y : ℝ)
    (hf : ContDiffAt ℝ 2 f (x, y))
    (hD : articleSphereDenominatorCoord x y (f (x, y)) ≠ 0) :
    ArticleSphereConformalGraphCoordinateDerivatives
      (articleSphereGraphChartDensity f)
      (articleSphereGraphChartSlopeX f) (articleSphereGraphChartSlopeY f)
      (articleSphereGraphChartAxisRotationX a₀ a₁ a₂ f)
      (articleSphereGraphChartAxisRotationY a₀ a₁ a₂ f)
      (articleSphereGraphChartAxisRotationZ a₀ a₁ a₂ f)
      (articleSphereGraphChartAreaWeight f)
      x y (flatGraphHeightFxx f (x, y)) (flatGraphHeightFxy f (x, y))
      (flatGraphHeightFyy f (x, y))
      (articleSphereConformalDensityGraphXDerivative
        x y (f (x, y)) (flatGraphHeightPx f (x, y)))
      (articleSphereConformalDensityGraphYDerivative
        x y (f (x, y)) (flatGraphHeightPy f (x, y)))
      (articleSphereGraphChartAxisRotationTangentX a₀ a₁ a₂ f (x, y)).1
      (articleSphereGraphChartAxisRotationTangentY a₀ a₁ a₂ f (x, y)).1
      (articleSphereGraphChartAxisRotationTangentX a₀ a₁ a₂ f (x, y)).2.1
      (articleSphereGraphChartAxisRotationTangentY a₀ a₁ a₂ f (x, y)).2.1
      (articleSphereGraphChartAxisRotationTangentX a₀ a₁ a₂ f (x, y)).2.2
      (articleSphereGraphChartAxisRotationTangentY a₀ a₁ a₂ f (x, y)).2.2 := by
  let D := flatGraphKillingCoordinateDerivatives_of_c2 f x y 0 0 0 hf
  have hVx := hasDerivAt_articleSphereGraphChartAxisRotation_x a₀ a₁ a₂ f x y hf
  have hVy := hasDerivAt_articleSphereGraphChartAxisRotation_y a₀ a₁ a₂ f x y hf
  constructor
  · simpa [articleSphereGraphChartSlopeX] using D.px_x
  · simpa [articleSphereGraphChartSlopeY] using D.py_x
  · simpa [articleSphereGraphChartSlopeX] using D.px_y
  · simpa [articleSphereGraphChartSlopeY] using D.py_y
  · exact hasDerivAt_articleSphereGraphChartDensity_x f x y hf hD
  · exact hasDerivAt_articleSphereGraphChartDensity_y f x y hf hD
  · simpa [articleSphereGraphChartAxisRotationX,
      articleSphereGraphChartAxisRotation] using hVx.hasFDerivAt.fst.hasDerivAt
  · simpa [articleSphereGraphChartAxisRotationX,
      articleSphereGraphChartAxisRotation] using hVy.hasFDerivAt.fst.hasDerivAt
  · simpa [articleSphereGraphChartAxisRotationY,
      articleSphereGraphChartAxisRotation] using hVx.hasFDerivAt.snd.fst.hasDerivAt
  · simpa [articleSphereGraphChartAxisRotationY,
      articleSphereGraphChartAxisRotation] using hVy.hasFDerivAt.snd.fst.hasDerivAt
  · simpa [articleSphereGraphChartAxisRotationZ,
      articleSphereGraphChartAxisRotation] using hVx.hasFDerivAt.snd.snd.hasDerivAt
  · simpa [articleSphereGraphChartAxisRotationZ,
      articleSphereGraphChartAxisRotation] using hVy.hasFDerivAt.snd.snd.hasDerivAt
  · simpa [articleSphereGraphChartAreaWeight, articleSphereGraphChartSlopeX,
      articleSphereGraphChartSlopeY] using D.w_x
  · simpa [articleSphereGraphChartAreaWeight, articleSphereGraphChartSlopeX,
      articleSphereGraphChartSlopeY] using D.w_y

/-- The pointwise source law for the actual Xi-chart current on a `C²`
graph. Every derivative used in the divergence is derived from the graph and
the explicit chart formulas; the regular-chart denominator is the only chart
domain premise. -/
theorem articleSphereGraphChartCurrent_divergence_eq_source_of_c2
    (a₀ a₁ a₂ : ℝ) (f : ArticleSphereGraphDomain → ℝ) (x y : ℝ)
    (hf : ContDiffAt ℝ 2 f (x, y))
    (hD : articleSphereDenominatorCoord x y (f (x, y)) ≠ 0) :
    deriv (fun t => (articleSphereConformalGraphCurrent
      (articleSphereGraphChartDensity f)
      (articleSphereGraphChartSlopeX f) (articleSphereGraphChartSlopeY f)
      (articleSphereGraphChartAxisRotationX a₀ a₁ a₂ f)
      (articleSphereGraphChartAxisRotationY a₀ a₁ a₂ f)
      (articleSphereGraphChartAxisRotationZ a₀ a₁ a₂ f)
      (articleSphereGraphChartAreaWeight f) (t, y)).1) x +
      deriv (fun t => (articleSphereConformalGraphCurrent
        (articleSphereGraphChartDensity f)
        (articleSphereGraphChartSlopeX f) (articleSphereGraphChartSlopeY f)
        (articleSphereGraphChartAxisRotationX a₀ a₁ a₂ f)
        (articleSphereGraphChartAxisRotationY a₀ a₁ a₂ f)
        (articleSphereGraphChartAxisRotationZ a₀ a₁ a₂ f)
        (articleSphereGraphChartAreaWeight f) (x, t)).2) y =
      articleSphereGraphChartDensity f (x, y) *
        articleSphereGraphChartAreaWeight f (x, y) *
          (flatGraphMeanCurvatureTrace
              (flatGraphHeightPx f (x, y)) (flatGraphHeightPy f (x, y))
              (flatGraphHeightFxx f (x, y)) (flatGraphHeightFxy f (x, y))
              (flatGraphHeightFyy f (x, y))
              (articleSphereGraphChartAreaWeight f (x, y)) -
            2 * dot3 (flatGraphUnitNormalWithWeight
              (flatGraphHeightPx f (x, y)) (flatGraphHeightPy f (x, y))
              (articleSphereGraphChartAreaWeight f (x, y)))
              (articleSphereConformalPotentialGradientCoord
                x y (f (x, y)))) *
          dot3 (articleSphereGraphChartAxisRotation a₀ a₁ a₂ f (x, y))
            (flatGraphUnitNormalWithWeight
              (flatGraphHeightPx f (x, y)) (flatGraphHeightPy f (x, y))
              (articleSphereGraphChartAreaWeight f (x, y))) := by
  let rhoX := articleSphereConformalDensityGraphXDerivative
    x y (f (x, y)) (flatGraphHeightPx f (x, y))
  let rhoY := articleSphereConformalDensityGraphYDerivative
    x y (f (x, y)) (flatGraphHeightPy f (x, y))
  let VX := articleSphereGraphChartAxisRotationTangentX a₀ a₁ a₂ f (x, y)
  let VY := articleSphereGraphChartAxisRotationTangentY a₀ a₁ a₂ f (x, y)
  let D := articleSphereConformalGraphCoordinateDerivatives_of_c2
    a₀ a₁ a₂ f x y hf hD
  have C : ArticleSphereConformalGraphChartDerivativeFormulas
      a₀ a₁ a₂ f x y rhoX rhoY VX.1 VY.1
        VX.2.1 VY.2.1 VX.2.2 VY.2.2 := by
    constructor <;> rfl
  simpa [rhoX, rhoY, VX, VY] using
    articleSphereGraphChartCurrent_divergence_eq_source
      a₀ a₁ a₂ f x y
      (flatGraphHeightFxx f (x, y)) (flatGraphHeightFxy f (x, y))
      (flatGraphHeightFyy f (x, y)) rhoX rhoY
      VX.1 VY.1 VX.2.1 VY.2.1 VX.2.2 VY.2.2 hD D C

/-! The next adapters quantify the pointwise source and record the straight
free-boundary edge cancellation for the same actual graph current. -/

/-- The scalar conformal mean-curvature factor in the exact Xi-chart
Killing-current source. -/
def articleSphereGraphChartConformalMeanCurvatureFactor
    (f : ArticleSphereGraphDomain → ℝ) (x y : ℝ) : ℝ :=
  flatGraphMeanCurvatureTrace
      (flatGraphHeightPx f (x, y)) (flatGraphHeightPy f (x, y))
      (flatGraphHeightFxx f (x, y)) (flatGraphHeightFxy f (x, y))
      (flatGraphHeightFyy f (x, y)) (articleSphereGraphChartAreaWeight f (x, y)) -
    2 * dot3
      (flatGraphUnitNormalWithWeight
        (flatGraphHeightPx f (x, y)) (flatGraphHeightPy f (x, y))
        (articleSphereGraphChartAreaWeight f (x, y)))
      (articleSphereConformalPotentialGradientCoord x y (f (x, y)))

/-- The Xi-chart graph current has zero horizontal component on its flat
spherical edge whenever the graph satisfies the free-boundary Neumann
condition. -/
theorem articleSphereGraphChartCurrent_fst_eq_zero_of_neumann
    (a₀ a₁ a₂ : ℝ) (f : ArticleSphereGraphDomain → ℝ) (y : ℝ)
    (hNeumann : flatGraphHeightPx f (0, y) = 0) :
    (articleSphereConformalGraphCurrent
      (articleSphereGraphChartDensity f)
      (articleSphereGraphChartSlopeX f) (articleSphereGraphChartSlopeY f)
      (articleSphereGraphChartAxisRotationX a₀ a₁ a₂ f)
      (articleSphereGraphChartAxisRotationY a₀ a₁ a₂ f)
      (articleSphereGraphChartAxisRotationZ a₀ a₁ a₂ f)
      (articleSphereGraphChartAreaWeight f) (0, y)).1 = 0 := by
  simp [articleSphereConformalGraphCurrent,
    articleSphereGraphChartSlopeX, articleSphereGraphChartAxisRotationX,
    articleSphereGraphChartAxisRotation, articleSphereAxisRotationPullbackCoord,
    hNeumann]

/-- The angular component of the actual Xi-chart graph current in polar
coordinates on the half-disk chart. -/
def articleSphereGraphChartPolarAngularCurrent
    (a₀ a₁ a₂ : ℝ) (f : ArticleSphereGraphDomain → ℝ)
    (r θ : ℝ) : ℝ :=
  let J := articleSphereConformalGraphCurrent
    (articleSphereGraphChartDensity f)
    (articleSphereGraphChartSlopeX f) (articleSphereGraphChartSlopeY f)
    (articleSphereGraphChartAxisRotationX a₀ a₁ a₂ f)
    (articleSphereGraphChartAxisRotationY a₀ a₁ a₂ f)
    (articleSphereGraphChartAxisRotationZ a₀ a₁ a₂ f)
    (articleSphereGraphChartAreaWeight f) (r * Real.cos θ, r * Real.sin θ);
  -Real.sin θ * J.1 + Real.cos θ * J.2

/-- The polar angular current vanishes at any straight-edge angle `cos θ=0`
when the graph satisfies Neumann data along the full edge. -/
theorem articleSphereGraphChartPolarAngularCurrent_eq_zero_of_neumann_edge
    (a₀ a₁ a₂ : ℝ) (f : ArticleSphereGraphDomain → ℝ)
    (r θ : ℝ) (hcos : Real.cos θ = 0)
    (hNeumann : ∀ y, flatGraphHeightPx f (0, y) = 0) :
    articleSphereGraphChartPolarAngularCurrent a₀ a₁ a₂ f r θ = 0 := by
  unfold articleSphereGraphChartPolarAngularCurrent
  simp only [hcos, mul_zero, zero_mul, add_zero]
  rw [articleSphereGraphChartCurrent_fst_eq_zero_of_neumann
    a₀ a₁ a₂ f (r * Real.sin θ) (hNeumann (r * Real.sin θ))]
  ring


/-- A bounded conformal mean-curvature factor controls the actual Xi-chart
current divergence with the explicit density, graph area, and normal Killing
pairing constants. This is the pointwise source estimate needed before the
half-disk polar integration. -/
theorem articleSphereGraphChartCurrent_divergence_abs_le_of_factor_bounds
    (a₀ a₁ a₂ τ Cρ CW CH CV : ℝ)
    (f : ArticleSphereGraphDomain → ℝ) (x y : ℝ)
    (hf : ContDiffAt ℝ 2 f (x, y))
    (hD : articleSphereDenominatorCoord x y (f (x, y)) ≠ 0)
    (hCρ : 0 ≤ Cρ) (hCW : 0 ≤ CW) (hCH : 0 ≤ CH)
    (hρ : 0 ≤ articleSphereGraphChartDensity f (x, y) ∧
      articleSphereGraphChartDensity f (x, y) ≤ Cρ)
    (hW : 0 ≤ articleSphereGraphChartAreaWeight f (x, y) ∧
      articleSphereGraphChartAreaWeight f (x, y) ≤ CW)
    (hH : |articleSphereGraphChartConformalMeanCurvatureFactor f x y| ≤
      CH * τ ^ 2)
    (hVN : |dot3 (articleSphereGraphChartAxisRotation a₀ a₁ a₂ f (x, y))
      (flatGraphUnitNormalWithWeight
        (flatGraphHeightPx f (x, y)) (flatGraphHeightPy f (x, y))
        (articleSphereGraphChartAreaWeight f (x, y)))| ≤ CV) :
    |deriv (fun t => (articleSphereConformalGraphCurrent
      (articleSphereGraphChartDensity f)
      (articleSphereGraphChartSlopeX f) (articleSphereGraphChartSlopeY f)
      (articleSphereGraphChartAxisRotationX a₀ a₁ a₂ f)
      (articleSphereGraphChartAxisRotationY a₀ a₁ a₂ f)
      (articleSphereGraphChartAxisRotationZ a₀ a₁ a₂ f)
      (articleSphereGraphChartAreaWeight f) (t, y)).1) x +
      deriv (fun t => (articleSphereConformalGraphCurrent
        (articleSphereGraphChartDensity f)
        (articleSphereGraphChartSlopeX f) (articleSphereGraphChartSlopeY f)
        (articleSphereGraphChartAxisRotationX a₀ a₁ a₂ f)
        (articleSphereGraphChartAxisRotationY a₀ a₁ a₂ f)
        (articleSphereGraphChartAxisRotationZ a₀ a₁ a₂ f)
        (articleSphereGraphChartAreaWeight f) (x, t)).2) y| ≤
      Cρ * CW * CH * CV * τ ^ 2 := by
  rw [articleSphereGraphChartCurrent_divergence_eq_source_of_c2
    a₀ a₁ a₂ f x y hf hD]
  have hρabs : |articleSphereGraphChartDensity f (x, y)| ≤ Cρ := by
    rw [abs_of_nonneg hρ.1]
    exact hρ.2
  have hWabs : |articleSphereGraphChartAreaWeight f (x, y)| ≤ CW := by
    rw [abs_of_nonneg hW.1]
    exact hW.2
  have hCHτ : 0 ≤ CH * τ ^ 2 := mul_nonneg hCH (sq_nonneg τ)
  calc
    _ = |articleSphereGraphChartDensity f (x, y)| *
          |articleSphereGraphChartAreaWeight f (x, y)| *
          |articleSphereGraphChartConformalMeanCurvatureFactor f x y| *
          |dot3 (articleSphereGraphChartAxisRotation a₀ a₁ a₂ f (x, y))
            (flatGraphUnitNormalWithWeight
              (flatGraphHeightPx f (x, y)) (flatGraphHeightPy f (x, y))
              (articleSphereGraphChartAreaWeight f (x, y)))| := by
      simp only [abs_mul, articleSphereGraphChartConformalMeanCurvatureFactor]
    _ ≤ Cρ * CW * (CH * τ ^ 2) * CV := by
      gcongr
    _ = Cρ * CW * CH * CV * τ ^ 2 := by ring

end Steklov.Realization.Analytic


