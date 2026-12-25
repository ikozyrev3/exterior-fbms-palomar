module

public import SteklovLean.Realization.Finite.ExteriorTarget

@[expose] public section

/-! Algebraic identities for the sphere chart used at free-boundary bridges.

The chart is the literal rational map from Section 6 of the pinned source.
This file proves its exact sphere/exterior defining-function identity; it
does not assert that the map is a smooth conformal chart.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators RealInnerProductSpace ContDiff
namespace SteklovLean.Realization.Finite

def sphereChartXAxis : ExteriorAmbient := EuclideanSpace.single 0 1

/-- The denominator `1 - x + |Y|²/4` in the article's sphere chart. -/
def sphereChartDenom (Y : ExteriorAmbient) : ℝ :=
  1 - Y.ofLp 0 + ‖Y‖ ^ 2 / 4

def sphereChartNumerator (Y : ExteriorAmbient) : ExteriorAmbient :=
  Y - (‖Y‖ ^ 2 / 2) • sphereChartXAxis

/-- The rational chart `Xi` from the source's Section 6. -/
def sphereChart (Y : ExteriorAmbient) : ExteriorAmbient :=
  sphereChartXAxis + (sphereChartDenom Y)⁻¹ • sphereChartNumerator Y

def sphereChartFirstCoordinateCLM : ExteriorAmbient →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0

/-- Derivative of the scalar denominator at the point `Y`. -/
def sphereChartDenomDerivative (Y : ExteriorAmbient) : ExteriorAmbient →L[ℝ] ℝ :=
  -sphereChartFirstCoordinateCLM + (1 / 4 : ℝ) • (2 • innerSL ℝ Y)

/-- Derivative of the vector numerator at the point `Y`. -/
def sphereChartNumeratorDerivative (Y : ExteriorAmbient) :
    ExteriorAmbient →L[ℝ] ExteriorAmbient :=
  ContinuousLinearMap.id ℝ ExteriorAmbient -
    ((1 / 2 : ℝ) • (2 • innerSL ℝ Y)).smulRight sphereChartXAxis

/-- Derivative of the reciprocal denominator at `Y`. -/
def sphereChartInverseDenomDerivative (Y : ExteriorAmbient) :
    ExteriorAmbient →L[ℝ] ℝ :=
  (ContinuousLinearMap.toSpanSingleton ℝ (-(sphereChartDenom Y ^ 2)⁻¹)).comp
    (sphereChartDenomDerivative Y)

/-- The chain-rule differential of the rational chart, defined from the
derivatives of its numerator and denominator. -/
def sphereChartDerivative (Y : ExteriorAmbient) :
    ExteriorAmbient →L[ℝ] ExteriorAmbient :=
  (sphereChartDenom Y)⁻¹ • sphereChartNumeratorDerivative Y +
    (sphereChartInverseDenomDerivative Y).smulRight (sphereChartNumerator Y)

theorem sphereChart_hasFDerivAt (Y : ExteriorAmbient)
    (hd : sphereChartDenom Y ≠ 0) :
    HasFDerivAt sphereChart (sphereChartDerivative Y) Y := by
  have hcoord : HasFDerivAt (fun Z : ExteriorAmbient => Z.ofLp 0)
      sphereChartFirstCoordinateCLM Y := by
    simpa [sphereChartFirstCoordinateCLM, PiLp.proj_apply] using
      (sphereChartFirstCoordinateCLM.hasFDerivAt (x := Y))
  have hnorm : HasFDerivAt (fun Z : ExteriorAmbient => ‖Z‖ ^ 2)
      (2 • innerSL ℝ Y) Y := (hasStrictFDerivAt_norm_sq Y).hasFDerivAt
  have hD0 := (hcoord.const_sub (1 : ℝ)).add (hnorm.const_mul (1 / 4 : ℝ))
  have hD : HasFDerivAt sphereChart (sphereChartDerivative Y) Y := by
    have hDenom : HasFDerivAt sphereChartDenom (sphereChartDenomDerivative Y) Y := by
      apply hD0.congr_of_eventuallyEq
      filter_upwards with Z
      dsimp [sphereChartDenom]
      ring
    have hNormHalf := hnorm.const_mul (1 / 2 : ℝ)
    have hN0 := (hasFDerivAt_id Y).sub (hNormHalf.smul_const sphereChartXAxis)
    have hN : HasFDerivAt sphereChartNumerator (sphereChartNumeratorDerivative Y) Y := by
      apply hN0.congr_of_eventuallyEq
      filter_upwards with Z
      dsimp [sphereChartNumerator]
      simp [div_eq_mul_inv, mul_comm]
    have hInv : HasFDerivAt ((fun x : ℝ => x⁻¹) ∘ sphereChartDenom)
        (sphereChartInverseDenomDerivative Y) Y :=
      (hasFDerivAt_inv (x := sphereChartDenom Y) hd).comp Y hDenom
    have hProduct := hInv.smul hN
    have hChart := HasFDerivAt.const_add (c := sphereChartXAxis) hProduct
    change HasFDerivAt sphereChart (sphereChartDerivative Y) Y
    change HasFDerivAt (fun Z : ExteriorAmbient =>
      sphereChartXAxis + ((fun x : ℝ => x⁻¹) (sphereChartDenom Z)) • sphereChartNumerator Z)
      (sphereChartDerivative Y) Y at hChart
    exact hChart
  exact hD
theorem sphereChart_fderiv (Y : ExteriorAmbient)
    (hd : sphereChartDenom Y ≠ 0) :
    fderiv ℝ sphereChart Y = sphereChartDerivative Y :=
  (sphereChart_hasFDerivAt Y hd).fderiv

theorem sphereChart_fderiv_zero :
    fderiv ℝ sphereChart 0 = ContinuousLinearMap.id ℝ ExteriorAmbient := by
  rw [sphereChart_fderiv]
  · ext v
    simp [sphereChartDerivative, sphereChartNumeratorDerivative,
      sphereChartInverseDenomDerivative, sphereChartDenomDerivative,
      sphereChartNumerator, sphereChartDenom, sphereChartFirstCoordinateCLM]
  · simp [sphereChartDenom]

theorem sphereChartDerivative_apply (Y v : ExteriorAmbient) :
    sphereChartDerivative Y v =
      (sphereChartDenom Y)⁻¹ •
          (v - inner ℝ Y v • sphereChartXAxis) +
        ((v.ofLp 0 - inner ℝ Y v / 2) / (sphereChartDenom Y) ^ 2) •
          sphereChartNumerator Y := by
  simp [sphereChartDerivative, sphereChartNumeratorDerivative,
    sphereChartInverseDenomDerivative, sphereChartDenomDerivative,
    sphereChartNumerator, sphereChartFirstCoordinateCLM,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, innerSL]
  module

theorem inner_sphereChartXAxis_left (Y : ExteriorAmbient) :
    inner ℝ sphereChartXAxis Y = Y.ofLp 0 := by
  rw [PiLp.inner_apply]
  simp [sphereChartXAxis, EuclideanSpace.single, PiLp.single_apply]

theorem inner_sphereChartXAxis_right (Y : ExteriorAmbient) :
    inner ℝ Y sphereChartXAxis = Y.ofLp 0 := by
  rw [real_inner_comm]
  exact inner_sphereChartXAxis_left Y

theorem inner_sphereChartXAxis_self :
    inner ℝ sphereChartXAxis sphereChartXAxis = 1 := by
  rw [PiLp.inner_apply]
  simp [sphereChartXAxis, EuclideanSpace.single, PiLp.single_apply]

/-- The differential of the sphere chart is conformal, with the exact scale
factor appearing in the article's local metric formula. -/
theorem sphereChartDerivative_inner (Y v w : ExteriorAmbient)
    (hd : sphereChartDenom Y ≠ 0) :
    inner ℝ (sphereChartDerivative Y v) (sphereChartDerivative Y w) =
      inner ℝ v w / (sphereChartDenom Y) ^ 2 := by
  let d := sphereChartDenom Y
  let r := ‖Y‖ ^ 2
  let a := inner ℝ Y v
  let b := inner ℝ Y w
  let av := v.ofLp 0 - a / 2
  let aw := w.ofLp 0 - b / 2
  let Cv := v - a • sphereChartXAxis
  let Cw := w - b • sphereChartXAxis
  let N := sphereChartNumerator Y
  have hCC : inner ℝ Cv Cw = inner ℝ v w - b * v.ofLp 0 - a * w.ofLp 0 + a * b := by
    dsimp [Cv, Cw]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, starRingEnd_apply, star_trivial]
    rw [inner_sphereChartXAxis_right, inner_sphereChartXAxis_left,
      inner_sphereChartXAxis_self]
    ring
  have hCN_generic (z : ExteriorAmbient) :
      inner ℝ (z - (inner ℝ Y z) • sphereChartXAxis) N =
        (inner ℝ Y z) * d - r / 2 * (z.ofLp 0 - (inner ℝ Y z) / 2) := by
    dsimp [N, sphereChartNumerator]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, starRingEnd_apply, star_trivial]
    rw [real_inner_comm z Y, inner_sphereChartXAxis_right,
      inner_sphereChartXAxis_left, inner_sphereChartXAxis_self]
    dsimp [d, r, sphereChartDenom]
    ring
  have hCN : inner ℝ Cv N = a * d - r / 2 * av := by
    simpa [Cv, a, av] using hCN_generic v
  have hNC : inner ℝ N Cw = b * d - r / 2 * aw := by
    rw [real_inner_comm]
    simpa [Cw, b, aw] using hCN_generic w
  have hNN : inner ℝ N N = r * d := by
    dsimp [N, sphereChartNumerator]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, starRingEnd_apply, star_trivial]
    simp only [inner_sphereChartXAxis_left, inner_sphereChartXAxis_right]
    have hYY : inner ℝ Y Y = ‖Y‖ ^ 2 := by
      simp
    rw [hYY]
    simp [sphereChartXAxis, EuclideanSpace.single]
    dsimp [d, r, sphereChartDenom]
    ring
  rw [sphereChartDerivative_apply Y v, sphereChartDerivative_apply Y w]
  change inner ℝ (d⁻¹ • Cv + (av / d ^ 2) • N)
    (d⁻¹ • Cw + (aw / d ^ 2) • N) = inner ℝ v w / d ^ 2
  simp only [inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, starRingEnd_apply, star_trivial]
  rw [hCC, hCN, hNC, hNN]
  dsimp [r, a, b, av, aw]
  have hdD : d ≠ 0 := by simpa [d] using hd
  field_simp [hdD]
  ring

/-! Pullback of the Euclidean metric by the sphere chart, expressed through
the Fréchet derivative. -/
theorem sphereChart_fderiv_inner (Y v w : ExteriorAmbient)
    (hd : sphereChartDenom Y ≠ 0) :
    inner ℝ ((fderiv ℝ sphereChart Y) v) ((fderiv ℝ sphereChart Y) w) =
      inner ℝ v w / (sphereChartDenom Y) ^ 2 := by
  rw [sphereChart_fderiv Y hd]
  simpa using sphereChartDerivative_inner Y v w hd

/-- Reflection in the local boundary plane `x = 0`. -/
def sphereChartPlaneReflection (Y : ExteriorAmbient) : ExteriorAmbient :=
  Y - (2 * Y.ofLp 0) • sphereChartXAxis

/-- Numerator in the article's explicit inverse stereographic formula. -/
def sphereChartInverseNumerator (X : ExteriorAmbient) : ExteriorAmbient :=
  (‖X‖ ^ 2 - 1) • EuclideanSpace.single 0 1 +
    (2 * X.ofLp 1) • EuclideanSpace.single 1 1 +
    (2 * X.ofLp 2) • EuclideanSpace.single 2 1

/-- The explicit inverse formula displayed in item (6) of the source's chart
lemma, written with zero-based coordinates on `Fin 3`. -/
def sphereChartInverse (X : ExteriorAmbient) : ExteriorAmbient :=
  (2 / ‖X + sphereChartXAxis‖ ^ 2) • sphereChartInverseNumerator X

@[simp] theorem sphereChart_zero : sphereChart 0 = sphereChartXAxis := by
  simp [sphereChart, sphereChartDenom, sphereChartNumerator]

theorem sphereChart_axis_coord (Y : ExteriorAmbient) :
    (sphereChart Y).ofLp 0 =
      1 + (Y.ofLp 0 - ‖Y‖ ^ 2 / 2) / sphereChartDenom Y := by
  simp [sphereChart, sphereChartNumerator, sphereChartXAxis, smul_eq_mul, div_eq_mul_inv]
  ring

theorem sphereChart_other_coord (Y : ExteriorAmbient) (i : Fin 3) (hi : i ≠ 0) :
    (sphereChart Y).ofLp i = Y.ofLp i / sphereChartDenom Y := by
  simp [sphereChart, sphereChartNumerator, sphereChartXAxis, hi, smul_eq_mul, div_eq_mul_inv]
  ring

theorem sphereChartPlaneReflection_axis_coord (Y : ExteriorAmbient) :
    (sphereChartPlaneReflection Y).ofLp 0 = -Y.ofLp 0 := by
  simp [sphereChartPlaneReflection, sphereChartXAxis, smul_eq_mul]
  ring

theorem sphereChartPlaneReflection_other_coord (Y : ExteriorAmbient)
    (i : Fin 3) (hi : i ≠ 0) :
    (sphereChartPlaneReflection Y).ofLp i = Y.ofLp i := by
  simp [sphereChartPlaneReflection, sphereChartXAxis, hi, smul_eq_mul]

theorem sphereChartInverse_axis_coord (X : ExteriorAmbient) :
    (sphereChartInverse X).ofLp 0 =
      (2 / ‖X + sphereChartXAxis‖ ^ 2) * (‖X‖ ^ 2 - 1) := by
  simp [sphereChartInverse, sphereChartInverseNumerator, smul_eq_mul]

theorem sphereChartInverse_first_transverse_coord (X : ExteriorAmbient) :
    (sphereChartInverse X).ofLp 1 =
      (2 / ‖X + sphereChartXAxis‖ ^ 2) * (2 * X.ofLp 1) := by
  simp [sphereChartInverse, sphereChartInverseNumerator, smul_eq_mul]

theorem sphereChartInverse_second_transverse_coord (X : ExteriorAmbient) :
    (sphereChartInverse X).ofLp 2 =
      (2 / ‖X + sphereChartXAxis‖ ^ 2) * (2 * X.ofLp 2) := by
  simp [sphereChartInverse, sphereChartInverseNumerator, smul_eq_mul]

theorem sphereChart_norm_sq_coords (Y : ExteriorAmbient) :
    ‖Y‖ ^ 2 = Y.ofLp 0 ^ 2 + Y.ofLp 1 ^ 2 + Y.ofLp 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs]
  ring_nf

/-- The article sphere-chart denominator is exactly one quarter of the
squared distance to its excluded pole `2 * e₁`. This gives an exact global
criterion for where the rational chart is defined, including points outside
the unit neighborhood on which its local diffeomorphism property is proved. -/
theorem sphereChartDenom_eq_fourth_sq_distance_to_pole (Y : ExteriorAmbient) :
    sphereChartDenom Y = (1 / 4 : ℝ) * ‖Y - 2 • sphereChartXAxis‖ ^ 2 := by
  rw [sphereChartDenom, sphereChart_norm_sq_coords Y,
    sphereChart_norm_sq_coords (Y - 2 • sphereChartXAxis)]
  simp [sphereChartXAxis]
  ring


theorem sphereChart_addXAxis_norm_sq (Z : ExteriorAmbient) :
    ‖Z + sphereChartXAxis‖ ^ 2 = ‖Z‖ ^ 2 + 2 * Z.ofLp 0 + 1 := by
  have h0 : (Z + sphereChartXAxis).ofLp 0 = Z.ofLp 0 + 1 := by
    simp [sphereChartXAxis]
  have h1 : (Z + sphereChartXAxis).ofLp 1 = Z.ofLp 1 := by
    simp [sphereChartXAxis]
  have h2 : (Z + sphereChartXAxis).ofLp 2 = Z.ofLp 2 := by
    simp [sphereChartXAxis]
  rw [sphereChart_norm_sq_coords (Z + sphereChartXAxis),
    sphereChart_norm_sq_coords Z, h0, h1, h2]
  ring_nf

theorem sphereChartPlaneReflection_norm_sq (Y : ExteriorAmbient) :
    ‖sphereChartPlaneReflection Y‖ ^ 2 = ‖Y‖ ^ 2 := by
  have hidx1 : (Fin.succ 0 : Fin 3) = 1 := by decide
  have hidx2 : (Fin.succ (Fin.succ 0) : Fin 3) = 2 := by decide
  have h : ‖sphereChartPlaneReflection Y‖ ^ 2 =
      (-Y.ofLp 0) ^ 2 + Y.ofLp 1 ^ 2 + Y.ofLp 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [sphereChartPlaneReflection_axis_coord]
    rw [sphereChartPlaneReflection_other_coord _ (Fin.succ 0) (by decide)]
    rw [sphereChartPlaneReflection_other_coord _ (Fin.succ (Fin.succ 0)) (by decide)]
    rw [hidx1, hidx2]
    ring_nf
  rw [h, sphereChart_norm_sq_coords]
  ring_nf

theorem sphereChartPlaneReflection_denom (Y : ExteriorAmbient) :
    sphereChartDenom (sphereChartPlaneReflection Y) =
      sphereChartDenom Y + 2 * Y.ofLp 0 := by
  unfold sphereChartDenom
  rw [sphereChartPlaneReflection_axis_coord, sphereChartPlaneReflection_norm_sq]
  ring

theorem sphereChart_axis_coord_simplified (Y : ExteriorAmbient)
    (hd : sphereChartDenom Y ≠ 0) :
    (sphereChart Y).ofLp 0 =
      (1 - ‖Y‖ ^ 2 / 4) / sphereChartDenom Y := by
  rw [sphereChart_axis_coord]
  field_simp [hd]
  unfold sphereChartDenom
  ring

/-- The chart's exact signed-distance identity. In particular, its coordinate
`x = 0` maps to the unit sphere, and positive `x` maps to the strict exterior. -/
theorem sphereChart_norm_sq_sub_one (Y : ExteriorAmbient)
    (hd : sphereChartDenom Y ≠ 0) :
    ‖sphereChart Y‖ ^ 2 - 1 = 2 * Y.ofLp 0 / sphereChartDenom Y := by
  have hidx1 : (Fin.succ 0 : Fin 3) = 1 := by decide
  have hidx2 : (Fin.succ (Fin.succ 0) : Fin 3) = 2 := by decide
  have hy : ‖Y‖ ^ 2 = Y.ofLp 0 ^ 2 + Y.ofLp 1 ^ 2 + Y.ofLp 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs]
    ring_nf
  have hx : ‖sphereChart Y‖ ^ 2 =
      ((1 - ‖Y‖ ^ 2 / 4) / sphereChartDenom Y) ^ 2 +
        (Y.ofLp 1 / sphereChartDenom Y) ^ 2 +
        (Y.ofLp 2 / sphereChartDenom Y) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [sphereChart_axis_coord_simplified Y hd]
    rw [sphereChart_other_coord Y (Fin.succ 0) (by decide)]
    rw [sphereChart_other_coord Y (Fin.succ (Fin.succ 0)) (by decide)]
    rw [hidx1, hidx2]
    ring_nf
  rw [hx]
  field_simp [hd]
  unfold sphereChartDenom
  rw [hy]
  <;> ring_nf

theorem sphereChart_norm_sq_eq_reflected_denom_div (Y : ExteriorAmbient)
    (hd : sphereChartDenom Y ≠ 0) :
    ‖sphereChart Y‖ ^ 2 =
      sphereChartDenom (sphereChartPlaneReflection Y) / sphereChartDenom Y := by
  have h := sphereChart_norm_sq_sub_one Y hd
  rw [sphereChartPlaneReflection_denom]
  have h' : ‖sphereChart Y‖ ^ 2 = 1 + 2 * Y.ofLp 0 / sphereChartDenom Y := by
    linarith
  rw [h']
  field_simp [hd]

theorem sphereChartDenom_pos_of_norm_lt_one (Y : ExteriorAmbient)
    (hY : ‖Y‖ < 1) : 0 < sphereChartDenom Y := by
  have hcoord : |Y.ofLp 0| ≤ ‖Y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le Y (0 : Fin 3)
  have hx : Y.ofLp 0 ≤ ‖Y‖ := abs_le.mp hcoord |>.2
  have hsq : 0 ≤ ‖Y‖ ^ 2 / 4 := by positivity
  unfold sphereChartDenom
  linarith

/-- Near the origin, the positive half-space part of the chart lies in the
article's closed exterior and in the radial collar where `Omega = |X|⁻¹`. -/
theorem sphereChart_norm_bounds (Y : ExteriorAmbient) (hY : ‖Y‖ < 1 / 4)
    (hx : 0 ≤ Y.ofLp 0) :
    1 ≤ ‖sphereChart Y‖ ∧ ‖sphereChart Y‖ ≤ 2 := by
  have hcoord : |Y.ofLp 0| ≤ ‖Y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le Y (0 : Fin 3)
  have hxupper : Y.ofLp 0 ≤ ‖Y‖ := abs_le.mp hcoord |>.2
  have hdpos := sphereChartDenom_pos_of_norm_lt_one Y (by linarith)
  have hdLower : 3 / 4 < sphereChartDenom Y := by
    unfold sphereChartDenom
    nlinarith [sq_nonneg ‖Y‖]
  have hfrac : 0 ≤ 2 * Y.ofLp 0 / sphereChartDenom Y :=
    div_nonneg (by positivity) (le_of_lt hdpos)
  have hfracUpper : 2 * Y.ofLp 0 / sphereChartDenom Y < 2 / 3 := by
    apply (div_lt_iff₀ hdpos).2
    have hleft : 2 * Y.ofLp 0 < 1 / 2 := by linarith
    have hright : 1 / 2 < (2 / 3 : ℝ) * sphereChartDenom Y := by linarith
    linarith
  have hnormsq : ‖sphereChart Y‖ ^ 2 =
      1 + 2 * Y.ofLp 0 / sphereChartDenom Y := by
    have ht := sphereChart_norm_sq_sub_one Y (ne_of_gt hdpos)
    linarith
  have hnormnonneg := norm_nonneg (sphereChart Y)
  constructor
  · apply (sq_le_sq₀ (by norm_num) hnormnonneg).mp
    nlinarith
  · apply (sq_le_sq₀ hnormnonneg (by norm_num)).mp
    nlinarith

/-- Smooth radial profile used for the article's auxiliary metric.  The
transition is flat at radii `2` and `3`, so the profile equals `r⁻¹` up to
radius `2` and is constant from radius `3` onward. -/
def articleAuxiliaryRadialOmegaProfile (r : ℝ) : ℝ :=
  Real.exp ((Real.smoothTransition (r - 2) - 1) * Real.log r)

/-- Ambient radial extension of the auxiliary conformal factor.  Its
smoothness is asserted on the article's exterior, where the radius is
strictly positive. -/
def articleAuxiliaryRadialOmegaAmbient (X : ExteriorAmbient) : ℝ :=
  articleAuxiliaryRadialOmegaProfile ‖X‖


theorem articleAuxiliaryRadialOmegaProfile_contDiffAt {r : ℝ} (hr : r ≠ 0) :
    ContDiffAt ℝ ∞ articleAuxiliaryRadialOmegaProfile r := by
  have htrans : ContDiffAt ℝ ∞ (fun s : ℝ => Real.smoothTransition (s - 2)) r := by
    exact (Real.smoothTransition.contDiff (n := ⊤)).contDiffAt.comp r
      ((contDiffAt_id (x := r)).sub (contDiffAt_const (c := (2 : ℝ)) (x := r)))
  have hlog : ContDiffAt ℝ ∞ Real.log r := Real.contDiffAt_log.mpr hr
  have harg : ContDiffAt ℝ ∞
      (fun s : ℝ => (Real.smoothTransition (s - 2) - 1) * Real.log s) r := by
    exact (htrans.sub (contDiffAt_const (c := (1 : ℝ)) (x := r))).mul hlog
  change ContDiffAt ℝ ∞
    (fun s : ℝ => Real.exp ((Real.smoothTransition (s - 2) - 1) * Real.log s)) r
  exact Real.contDiff_exp.contDiffAt.comp r harg

theorem articleAuxiliaryRadialOmegaAmbient_contDiffAt (X : ExteriorAmbient)
    (hX : X ≠ 0) : ContDiffAt ℝ ∞ articleAuxiliaryRadialOmegaAmbient X := by
  have hn : ContDiffAt ℝ ∞ (fun Y : ExteriorAmbient => ‖Y‖) X :=
    contDiffAt_norm ℝ hX
  have hr : ‖X‖ ≠ 0 := (norm_pos_iff.mpr hX).ne'
  change ContDiffAt ℝ ∞
    (articleAuxiliaryRadialOmegaProfile ∘ fun Y : ExteriorAmbient => ‖Y‖) X
  exact (articleAuxiliaryRadialOmegaProfile_contDiffAt hr).comp X hn


theorem articleAuxiliaryRadialOmegaProfile_pos (r : ℝ) :
    0 < articleAuxiliaryRadialOmegaProfile r := Real.exp_pos _

theorem articleAuxiliaryRadialOmegaProfile_eq_inv {r : ℝ} (hr : 0 < r)
    (h2 : r ≤ 2) : articleAuxiliaryRadialOmegaProfile r = r⁻¹ := by
  unfold articleAuxiliaryRadialOmegaProfile
  rw [Real.smoothTransition.zero_of_nonpos (by linarith : r - 2 ≤ 0)]
  have harg : (0 - 1) * Real.log r = -Real.log r := by ring
  rw [harg, Real.exp_neg, Real.exp_log hr]

theorem articleAuxiliaryRadialOmegaProfile_eq_one {r : ℝ} (h3 : 3 ≤ r) :
    articleAuxiliaryRadialOmegaProfile r = 1 := by
  unfold articleAuxiliaryRadialOmegaProfile
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ r - 2)]
  simp


theorem sphereChart_addXAxis_norm_sq_eq_four_div (Y : ExteriorAmbient)
    (hY : ‖Y‖ < 1) :
    ‖sphereChart Y + sphereChartXAxis‖ ^ 2 = 4 / sphereChartDenom Y := by
  have hdpos := sphereChartDenom_pos_of_norm_lt_one Y hY
  have hd := ne_of_gt hdpos
  have hnorm := sphereChart_norm_sq_sub_one Y hd
  have hnorm' : ‖sphereChart Y‖ ^ 2 =
      1 + 2 * Y.ofLp 0 / sphereChartDenom Y := by linarith
  rw [sphereChart_addXAxis_norm_sq, hnorm',
    sphereChart_axis_coord_simplified Y hd]
  field_simp [hd]
  unfold sphereChartDenom
  ring

/-- The explicit inverse formula in the source is a genuine left inverse of
the chart on the unit ball. -/
theorem sphereChartInverse_leftInverse (Y : ExteriorAmbient)
    (hY : ‖Y‖ < 1) : sphereChartInverse (sphereChart Y) = Y := by
  have hdpos := sphereChartDenom_pos_of_norm_lt_one Y hY
  have hd := ne_of_gt hdpos
  have hq := sphereChart_addXAxis_norm_sq_eq_four_div Y hY
  have hqpos : 0 < ‖sphereChart Y + sphereChartXAxis‖ ^ 2 := by
    rw [hq]
    exact div_pos (by norm_num) hdpos
  ext i
  fin_cases i
  · change (sphereChartInverse (sphereChart Y)).ofLp 0 = Y.ofLp 0
    rw [sphereChartInverse_axis_coord, sphereChart_norm_sq_sub_one Y hd, hq]
    field_simp [hd, ne_of_gt hqpos]
    ring
  · change (sphereChartInverse (sphereChart Y)).ofLp 1 = Y.ofLp 1
    rw [sphereChartInverse_first_transverse_coord,
      sphereChart_other_coord Y 1 (by decide), hq]
    field_simp [hd, ne_of_gt hqpos]
    ring
  · change (sphereChartInverse (sphereChart Y)).ofLp 2 = Y.ofLp 2
    rw [sphereChartInverse_second_transverse_coord,
      sphereChart_other_coord Y 2 (by decide), hq]
    field_simp [hd, ne_of_gt hqpos]
    ring

/-- The rational sphere chart is injective on its whole positive-denominator
domain. This algebraic inverse needs no unit-ball bound. -/
theorem sphereChartInverse_leftInverse_of_denom_pos (Y : ExteriorAmbient)
    (hdpos : 0 < sphereChartDenom Y) :
    sphereChartInverse (sphereChart Y) = Y := by
  have hd : sphereChartDenom Y ≠ 0 := hdpos.ne'
  have hnorm := sphereChart_norm_sq_sub_one Y hd
  have hnorm' : ‖sphereChart Y‖ ^ 2 = 1 + 2 * Y.ofLp 0 / sphereChartDenom Y := by
    linarith
  have hq : ‖sphereChart Y + sphereChartXAxis‖ ^ 2 =
      4 / sphereChartDenom Y := by
    rw [sphereChart_addXAxis_norm_sq, hnorm',
      sphereChart_axis_coord_simplified Y hd]
    field_simp [hd]
    unfold sphereChartDenom
    ring
  have hqpos : 0 < ‖sphereChart Y + sphereChartXAxis‖ ^ 2 := by
    rw [hq]
    positivity
  ext i
  fin_cases i
  · change (sphereChartInverse (sphereChart Y)).ofLp 0 = Y.ofLp 0
    rw [sphereChartInverse_axis_coord, sphereChart_norm_sq_sub_one Y hd, hq]
    field_simp [hd, ne_of_gt hqpos]
    ring
  · change (sphereChartInverse (sphereChart Y)).ofLp 1 = Y.ofLp 1
    rw [sphereChartInverse_first_transverse_coord,
      sphereChart_other_coord Y 1 (by decide), hq]
    field_simp [hd, ne_of_gt hqpos]
    ring
  · change (sphereChartInverse (sphereChart Y)).ofLp 2 = Y.ofLp 2
    rw [sphereChartInverse_second_transverse_coord,
      sphereChart_other_coord Y 2 (by decide), hq]
    field_simp [hd, ne_of_gt hqpos]
    ring

/-- Squared norm of the explicit inverse candidate, before cancellation of its
stereographic denominator. -/
theorem sphereChartInverse_norm_sq (X : ExteriorAmbient) :
    ‖sphereChartInverse X‖ ^ 2 =
      (2 / ‖X + sphereChartXAxis‖ ^ 2) ^ 2 *
        ((‖X‖ ^ 2 - 1) ^ 2 + 4 * X.ofLp 1 ^ 2 + 4 * X.ofLp 2 ^ 2) := by
  rw [sphereChart_norm_sq_coords, sphereChartInverse_axis_coord,
    sphereChartInverse_first_transverse_coord,
    sphereChartInverse_second_transverse_coord]
  ring

/-- The inverse candidate's squared norm factors as the ratio of distances
from the two antipodal chart poles. -/
theorem sphereChartInverse_norm_sq_distance (X : ExteriorAmbient)
    (hX : X + sphereChartXAxis ≠ 0) :
    ‖sphereChartInverse X‖ ^ 2 =
      4 * ‖X - sphereChartXAxis‖ ^ 2 / ‖X + sphereChartXAxis‖ ^ 2 := by
  have hp : ‖X + sphereChartXAxis‖ ^ 2 = ‖X‖ ^ 2 + 2 * X.ofLp 0 + 1 :=
    sphereChart_addXAxis_norm_sq X
  have hinner : inner ℝ X sphereChartXAxis = X.ofLp 0 := by
    exact inner_sphereChartXAxis_right X
  have hm : ‖X - sphereChartXAxis‖ ^ 2 = ‖X‖ ^ 2 - 2 * X.ofLp 0 + 1 := by
    rw [norm_sub_sq_real, hinner]
    have he : ‖sphereChartXAxis‖ ^ 2 = 1 := by
      simp [sphereChartXAxis, EuclideanSpace.single]
    nlinarith
  have hcoords := sphereChart_norm_sq_coords X
  have hfac : (‖X‖ ^ 2 - 1) ^ 2 + 4 * X.ofLp 1 ^ 2 + 4 * X.ofLp 2 ^ 2 =
      ‖X + sphereChartXAxis‖ ^ 2 * ‖X - sphereChartXAxis‖ ^ 2 := by
    rw [hp, hm, hcoords]
    ring
  have hpne : ‖X + sphereChartXAxis‖ ^ 2 ≠ 0 := by
    have hn : 0 < ‖X + sphereChartXAxis‖ := norm_pos_iff.mpr hX
    positivity
  rw [sphereChartInverse_norm_sq, hfac]
  field_simp [hpne]
  ring

/-- The denominator of the chart at the inverse candidate is explicitly
nonzero away from the south pole. -/
theorem sphereChartDenom_sphereChartInverse (X : ExteriorAmbient)
    (hX : X + sphereChartXAxis ≠ 0) :
    sphereChartDenom (sphereChartInverse X) =
      4 / ‖X + sphereChartXAxis‖ ^ 2 := by
  have hp : ‖X + sphereChartXAxis‖ ^ 2 ≠ 0 := by
    have hn : 0 < ‖X + sphereChartXAxis‖ := norm_pos_iff.mpr hX
    positivity
  rw [sphereChartDenom, sphereChartInverse_axis_coord,
    sphereChartInverse_norm_sq, sphereChart_norm_sq_coords X]
  field_simp [hp]
  rw [sphereChart_addXAxis_norm_sq X, sphereChart_norm_sq_coords X]
  ring

/-- The explicit inverse formula is a right inverse of the rational chart
away from its single stereographic pole. -/
theorem sphereChart_rightInverse (X : ExteriorAmbient)
    (hX : X + sphereChartXAxis ≠ 0) :
    sphereChart (sphereChartInverse X) = X := by
  have hp : ‖X + sphereChartXAxis‖ ^ 2 ≠ 0 := by
    have hn : 0 < ‖X + sphereChartXAxis‖ := norm_pos_iff.mpr hX
    positivity
  have hd := sphereChartDenom_sphereChartInverse X hX
  ext i
  fin_cases i
  · change (sphereChart (sphereChartInverse X)).ofLp 0 = X.ofLp 0
    rw [sphereChart_axis_coord (sphereChartInverse X),
      sphereChartInverse_axis_coord, hd, sphereChartInverse_norm_sq]
    rw [sphereChart_norm_sq_coords X]
    field_simp [hp]
    rw [sphereChart_addXAxis_norm_sq X, sphereChart_norm_sq_coords X]
    ring
  · change (sphereChart (sphereChartInverse X)).ofLp (Fin.succ 0) = X.ofLp 1
    rw [show (Fin.succ 0 : Fin 3) = 1 by decide]
    rw [sphereChart_other_coord _ (1 : Fin 3) (by decide),
      sphereChartInverse_first_transverse_coord, hd]
    field_simp [hp]
    ring
  · change (sphereChart (sphereChartInverse X)).ofLp (Fin.succ (Fin.succ 0)) = X.ofLp 2
    rw [show (Fin.succ (Fin.succ 0) : Fin 3) = 2 by decide]
    rw [sphereChart_other_coord _ (2 : Fin 3) (by decide),
      sphereChartInverse_second_transverse_coord, hd]
    field_simp [hp]
    ring

/-- The inverse candidate maps a fixed neighborhood of `e₁` into the unit
ball, so the two-sided identities hold on a genuine neighborhood of the
chart base point. -/
theorem sphereChart_addXAxis_norm_gt_of_near (X : ExteriorAmbient)
    (hX : ‖X - sphereChartXAxis‖ < 1 / 4) :
    7 / 4 < ‖X + sphereChartXAxis‖ := by
  have hsep : 2 - ‖X - sphereChartXAxis‖ ≤ ‖X + sphereChartXAxis‖ := by
    have h := norm_sub_norm_le ((2 : ℝ) • sphereChartXAxis)
      (sphereChartXAxis - X)
    have he : ‖sphereChartXAxis‖ = 1 := by
      have hs : ‖sphereChartXAxis‖ ^ 2 = 1 := by
        simp [sphereChartXAxis, EuclideanSpace.single]
      nlinarith [norm_nonneg sphereChartXAxis]
    have hfirst : ‖(2 : ℝ) • sphereChartXAxis‖ = 2 := by
      rw [norm_smul, he]
      norm_num
    have hsecond : ‖sphereChartXAxis - X‖ = ‖X - sphereChartXAxis‖ :=
      norm_sub_rev _ _
    have hthird : (2 : ℝ) • sphereChartXAxis -
        (sphereChartXAxis - X) = X + sphereChartXAxis := by
      module
    rw [hfirst, hsecond, hthird] at h
    exact h
  linarith

theorem sphereChartInverse_nearXAxis_norm_lt_one (X : ExteriorAmbient)
    (hX : ‖X - sphereChartXAxis‖ < 1 / 4) :
    ‖sphereChartInverse X‖ < 1 := by
  have hplower := sphereChart_addXAxis_norm_gt_of_near X hX
  have hp2 : 1 < ‖X + sphereChartXAxis‖ ^ 2 := by
    have hnorm : 1 < ‖X + sphereChartXAxis‖ := by linarith
    nlinarith [sq_nonneg (‖X + sphereChartXAxis‖ - 1)]
  have hm2 : ‖X - sphereChartXAxis‖ ^ 2 < (1 / 4 : ℝ) ^ 2 :=
    (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).2 hX
  have hXne : X + sphereChartXAxis ≠ 0 :=
    norm_pos_iff.mp (lt_trans (by norm_num) hplower)
  have hInvSq := sphereChartInverse_norm_sq_distance X hXne
  have hInvSqLt : ‖sphereChartInverse X‖ ^ 2 < 1 := by
    rw [hInvSq]
    apply (div_lt_iff₀ (by positivity : 0 < ‖X + sphereChartXAxis‖ ^ 2)).2
    nlinarith
  have hiff := sq_lt_sq₀ (a := ‖sphereChartInverse X‖) (b := (1 : ℝ))
    (norm_nonneg _) (by norm_num)
  exact hiff.mp (by simpa using hInvSqLt)

/-- The inverse pole stays a positive distance away on a fixed neighborhood
of the north chart point. -/
theorem sphereChart_nearXAxis_add_ne_zero (X : ExteriorAmbient)
    (hX : ‖X - sphereChartXAxis‖ < 1 / 4) :
    X + sphereChartXAxis ≠ 0 := by
  have hp : 0 < ‖X + sphereChartXAxis‖ := by
    exact lt_trans (by norm_num) (sphereChart_addXAxis_norm_gt_of_near X hX)
  exact norm_pos_iff.mp hp

theorem sphereChartDenom_contDiff : ContDiff ℝ ⊤ sphereChartDenom := by
  have h : sphereChartDenom = fun Y : ExteriorAmbient =>
      1 - Y.ofLp 0 + (Y.ofLp 0 ^ 2 + Y.ofLp 1 ^ 2 + Y.ofLp 2 ^ 2) / 4 := by
    funext Y
    dsimp [sphereChartDenom]
    rw [sphereChart_norm_sq_coords Y]
  rw [h]
  fun_prop

theorem sphereChartNumerator_contDiff : ContDiff ℝ ⊤ sphereChartNumerator := by
  have h : sphereChartNumerator = fun Y : ExteriorAmbient =>
      Y - ((Y.ofLp 0 ^ 2 + Y.ofLp 1 ^ 2 + Y.ofLp 2 ^ 2) / 2) • sphereChartXAxis := by
    funext Y
    dsimp [sphereChartNumerator]
    rw [sphereChart_norm_sq_coords Y]
  rw [h]
  fun_prop

theorem sphereChart_contDiffAt_of_denom_ne (Y : ExteriorAmbient)
    (hd : sphereChartDenom Y ≠ 0) : ContDiffAt ℝ ⊤ sphereChart Y := by
  have hden : ContDiffAt ℝ ⊤ sphereChartDenom Y :=
    sphereChartDenom_contDiff.contDiffAt
  have hnum : ContDiffAt ℝ ⊤ sphereChartNumerator Y :=
    sphereChartNumerator_contDiff.contDiffAt
  have hinv : ContDiffAt ℝ ⊤ (fun Z : ExteriorAmbient => (sphereChartDenom Z)⁻¹) Y :=
    hden.inv hd
  have hprod := hinv.smul hnum
  have hsum := (contDiffAt_const (c := sphereChartXAxis) (x := Y)).add hprod
  change ContDiffAt ℝ ⊤ (fun Z : ExteriorAmbient =>
    sphereChartXAxis + (sphereChartDenom Z)⁻¹ • sphereChartNumerator Z) Y
  exact hsum

theorem sphereChartInverseNumerator_contDiff :
    ContDiff ℝ ⊤ sphereChartInverseNumerator := by
  have h : sphereChartInverseNumerator = fun X : ExteriorAmbient =>
      ((X.ofLp 0 ^ 2 + X.ofLp 1 ^ 2 + X.ofLp 2 ^ 2) - 1) • EuclideanSpace.single 0 1 +
        (2 * X.ofLp 1) • EuclideanSpace.single 1 1 +
        (2 * X.ofLp 2) • EuclideanSpace.single 2 1 := by
    funext X
    dsimp [sphereChartInverseNumerator]
    rw [sphereChart_norm_sq_coords X]
  rw [h]
  fun_prop

theorem sphereChartInverseDenom_contDiff :
    ContDiff ℝ ⊤ (fun X : ExteriorAmbient => ‖X + sphereChartXAxis‖ ^ 2) := by
  have h : (fun X : ExteriorAmbient => ‖X + sphereChartXAxis‖ ^ 2) =
      fun X => X.ofLp 0 ^ 2 + X.ofLp 1 ^ 2 + X.ofLp 2 ^ 2 + 2 * X.ofLp 0 + 1 := by
    funext X
    rw [sphereChart_addXAxis_norm_sq X, sphereChart_norm_sq_coords X]
  rw [h]
  fun_prop

theorem sphereChartInverse_contDiffAt_of_not_southPole (X : ExteriorAmbient)
    (hX : X + sphereChartXAxis ≠ 0) : ContDiffAt ℝ ⊤ sphereChartInverse X := by
  have hp : ‖X + sphereChartXAxis‖ ^ 2 ≠ 0 := by
    have hn : 0 < ‖X + sphereChartXAxis‖ := norm_pos_iff.mpr hX
    positivity
  have hden : ContDiffAt ℝ ⊤
      (fun Z : ExteriorAmbient => ‖Z + sphereChartXAxis‖ ^ 2) X :=
    sphereChartInverseDenom_contDiff.contDiffAt
  have hnum : ContDiffAt ℝ ⊤ sphereChartInverseNumerator X :=
    sphereChartInverseNumerator_contDiff.contDiffAt
  have hscale : ContDiffAt ℝ ⊤
      (fun Z : ExteriorAmbient => 2 / ‖Z + sphereChartXAxis‖ ^ 2) X :=
    (contDiffAt_const (c := (2 : ℝ)) (x := X)).div hden hp
  change ContDiffAt ℝ ⊤ (fun Z : ExteriorAmbient =>
    (2 / ‖Z + sphereChartXAxis‖ ^ 2) • sphereChartInverseNumerator Z) X
  exact hscale.smul hnum


end SteklovLean.Realization.Finite


