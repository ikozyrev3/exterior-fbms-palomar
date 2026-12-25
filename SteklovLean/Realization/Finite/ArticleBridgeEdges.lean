module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import SteklovLean.Realization.Finite.ArticleBridgeDefinitions

@[expose] public section

/-! Exact scalar edge identities and the local sphere/exterior consequences
of the literal half-bridge formula.  Smallness of the raw vector and
positivity of its explicit radial coefficient are kept as hypotheses; the
article's uniform small-parameter estimate is not inferred here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
namespace SteklovLean.Realization.Finite

theorem articleBridgeHalfA_hasDerivAt (φ : ℝ) :
    HasDerivAt articleBridgeHalfA (-φ * Real.cos φ) φ := by
  have hleft : HasDerivAt (-Real.cos) (Real.sin φ) φ := by
    simpa using (Real.hasDerivAt_cos φ).neg
  have hprod : HasDerivAt (fun x : ℝ => x * Real.sin x)
      (Real.sin φ + φ * Real.cos φ) φ := by
    have h := (hasDerivAt_id φ).mul (Real.hasDerivAt_sin φ)
    convert! h using 1 <;> simp only [id_eq] <;> ring
  have h := hleft.sub hprod
  have heq : articleBridgeHalfA = (-Real.cos) - fun x : ℝ => x * Real.sin x := rfl
  rw [heq]
  convert! h using 1 <;> ring

theorem articleBridgeHalfA_deriv (φ : ℝ) :
    deriv articleBridgeHalfA φ = -φ * Real.cos φ :=
  (articleBridgeHalfA_hasDerivAt φ).deriv

theorem articleBridgeHalfE_hasDerivAt (φ : ℝ) :
    HasDerivAt articleBridgeHalfE
      ((1 / 2 : ℝ) * φ * Real.cos φ - (Real.pi ^ 2 / 8 - φ ^ 2 / 2) * Real.sin φ) φ := by
  have hsquare : HasDerivAt (fun x : ℝ => x ^ 2) (2 * φ) φ := by
    have h := (hasDerivAt_id φ).pow 2
    convert! h using 1 <;> simp only [id_eq] <;> ring
  have hconst : HasDerivAt (fun _ : ℝ => 3 / 2 + Real.pi ^ 2 / 8) 0 φ :=
    hasDerivAt_const φ (3 / 2 + Real.pi ^ 2 / 8)
  have hcoef : HasDerivAt (fun x : ℝ => 3 / 2 + Real.pi ^ 2 / 8 - x ^ 2 / 2)
      (-φ) φ := by
    have h := hconst.sub (hsquare.div_const (2 : ℝ))
    have heq : (fun x : ℝ => 3 / 2 + Real.pi ^ 2 / 8 - x ^ 2 / 2) =
        (fun _ : ℝ => 3 / 2 + Real.pi ^ 2 / 8) - fun x : ℝ => x ^ 2 / 2 := rfl
    rw [heq]
    convert! h using 1 <;> norm_num [id_eq]
  have hfirst := hcoef.mul (Real.hasDerivAt_cos φ)
  have hprod : HasDerivAt (fun x : ℝ => x * Real.sin x)
      (Real.sin φ + φ * Real.cos φ) φ := by
    have h := (hasDerivAt_id φ).mul (Real.hasDerivAt_sin φ)
    convert! h using 1 <;> simp only [id_eq] <;> ring
  have hsecond := hprod.const_mul (3 / 2 : ℝ)
  have h := hfirst.add hsecond
  have heq : articleBridgeHalfE =
      (fun x : ℝ => (3 / 2 + Real.pi ^ 2 / 8 - x ^ 2 / 2) * Real.cos x) +
        (fun x : ℝ => (3 / 2) * (x * Real.sin x)) := by
    funext x
    dsimp
    unfold articleBridgeHalfE
    ring
  rw [heq]
  convert! h using 1 <;> ring

theorem articleBridgeHalfE_deriv (φ : ℝ) :
    deriv articleBridgeHalfE φ =
      (1 / 2 : ℝ) * φ * Real.cos φ - (Real.pi ^ 2 / 8 - φ ^ 2 / 2) * Real.sin φ :=
  (articleBridgeHalfE_hasDerivAt φ).deriv

theorem articleBridgeHalfA_deriv_zero_at_edges (φ : ℝ)
    (hφ : φ = Real.pi / 2 ∨ φ = -Real.pi / 2) :
    deriv articleBridgeHalfA φ = 0 := by
  rw [articleBridgeHalfA_deriv]
  rcases hφ with hφ | hφ
  · rw [hφ, Real.cos_pi_div_two]
    ring
  · rw [hφ, neg_div, Real.cos_neg, Real.cos_pi_div_two]
    ring

theorem articleBridgeHalfE_deriv_zero_at_edges (φ : ℝ)
    (hφ : φ = Real.pi / 2 ∨ φ = -Real.pi / 2) :
    deriv articleBridgeHalfE φ = 0 := by
  rw [articleBridgeHalfE_deriv]
  rcases hφ with hφ | hφ
  · rw [hφ, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  · rw [hφ, neg_div, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring

theorem articleBridgeCosTwo_hasDerivAt (φ : ℝ) :
    HasDerivAt (fun x : ℝ => Real.cos (2 * x)) (-2 * Real.sin (2 * φ)) φ := by
  have h := (Real.hasDerivAt_cos (2 * φ)).comp φ
    ((hasDerivAt_id φ).const_mul (2 : ℝ))
  convert h using 1 <;> (try rfl) <;> ring

theorem articleBridgeCosTwo_deriv (φ : ℝ) :
    deriv (fun x : ℝ => Real.cos (2 * x)) φ = -2 * Real.sin (2 * φ) :=
  (articleBridgeCosTwo_hasDerivAt φ).deriv

theorem articleBridgeCosTwo_deriv_zero_at_edges (φ : ℝ)
    (hφ : φ = Real.pi / 2 ∨ φ = -Real.pi / 2) :
    deriv (fun x : ℝ => Real.cos (2 * x)) φ = 0 := by
  rw [articleBridgeCosTwo_deriv]
  rcases hφ with hφ | hφ
  · rw [hφ]
    have harg : 2 * (Real.pi / 2) = Real.pi := by ring
    rw [harg, Real.sin_pi]
    ring
  · rw [hφ]
    have harg : 2 * (-Real.pi / 2) = -Real.pi := by ring
    rw [harg, Real.sin_neg, Real.sin_pi]
    ring

theorem articleBridgeSphereCorrection_hasDerivAt (σ φ : ℝ) :
    HasDerivAt (articleBridgeSphereCorrection σ)
      (deriv articleBridgeHalfA φ * Real.cosh σ +
        deriv articleBridgeHalfE φ / Real.cosh σ) φ := by
  have hA := (articleBridgeHalfA_hasDerivAt φ).mul_const (Real.cosh σ)
  have hE := (articleBridgeHalfE_hasDerivAt φ).div_const (Real.cosh σ)
  have h := hA.add hE
  change HasDerivAt
    ((fun x => articleBridgeHalfA x * Real.cosh σ) +
      fun x => articleBridgeHalfE x / Real.cosh σ)
    (deriv articleBridgeHalfA φ * Real.cosh σ +
      deriv articleBridgeHalfE φ / Real.cosh σ) φ
  convert! h using 1
  rw [articleBridgeHalfA_deriv, articleBridgeHalfE_deriv]

theorem articleBridgeSphereCorrection_deriv_zero_at_edges (σ φ : ℝ)
    (hφ : φ = Real.pi / 2 ∨ φ = -Real.pi / 2) :
    deriv (articleBridgeSphereCorrection σ) φ = 0 := by
  rw [(articleBridgeSphereCorrection_hasDerivAt σ φ).deriv,
    articleBridgeHalfA_deriv_zero_at_edges φ hφ,
    articleBridgeHalfE_deriv_zero_at_edges φ hφ]
  ring

/-- The angular path of catenoid base coordinates used as the input of the
middle graph. -/
def articleBridgePlaneParam (a σ φ : ℝ) : ℝ × ℝ :=
  (a * Real.cosh σ * Real.cos φ, a * Real.cosh σ * Real.sin φ)

theorem articleBridgePlaneParam_hasDerivAt (a σ φ : ℝ) :
    HasDerivAt (articleBridgePlaneParam a σ)
      (-a * Real.cosh σ * Real.sin φ, a * Real.cosh σ * Real.cos φ) φ := by
  have hx := (Real.hasDerivAt_cos φ).const_mul (a * Real.cosh σ)
  have hy := (Real.hasDerivAt_sin φ).const_mul (a * Real.cosh σ)
  have h := hx.prodMk hy
  convert! h using 1 <;> ring


theorem articleBridgeMiddleGraph_phi_hasDerivAt_zero
    (a σ φ : ℝ) (B : ℝ → ℝ → ℝ)
    (hB : ContDiff ℝ 1 (fun p : ℝ × ℝ => B p.1 p.2))
    (hNeumann : ∀ y, (fderiv ℝ (fun p : ℝ × ℝ => B p.1 p.2) (0, y)) (1, 0) = 0)
    (hφ : φ = Real.pi / 2 ∨ φ = -Real.pi / 2) :
    HasDerivAt (fun θ : ℝ => B (a * Real.cosh σ * Real.cos θ)
      (a * Real.cosh σ * Real.sin θ)) 0 φ := by
  let P := articleBridgePlaneParam a σ
  let F : ℝ × ℝ → ℝ := fun p => B p.1 p.2
  have hp := articleBridgePlaneParam_hasDerivAt a σ φ
  have hcos : Real.cos φ = 0 := by
    rcases hφ with hφ | hφ
    · simp [hφ, Real.cos_pi_div_two]
    · simp [hφ, neg_div, Real.cos_neg, Real.cos_pi_div_two]
  have hPval : articleBridgePlaneParam a σ φ =
      (0, a * Real.cosh σ * Real.sin φ) := by
    ext <;> simp [articleBridgePlaneParam, hcos]
  have hdir : (-a * Real.cosh σ * Real.sin φ, a * Real.cosh σ * Real.cos φ) =
      (-a * Real.cosh σ * Real.sin φ) • (1, 0) := by
    rcases hφ with hφ | hφ
    · simp [hφ, Real.cos_pi_div_two]
    · simp [hφ, neg_div, Real.cos_neg, Real.cos_pi_div_two]
  have hcomp := ((hB.differentiable (by norm_num)).differentiableAt
    ).hasFDerivAt.comp_hasDerivAt φ hp
  rw [hPval, hdir, map_smul, hNeumann] at hcomp
  simp only [smul_zero] at hcomp
  change HasDerivAt (fun θ : ℝ => B (a * Real.cosh σ * Real.cos θ)
    (a * Real.cosh σ * Real.sin θ)) 0 φ at hcomp
  exact hcomp

/-- The coefficient multiplying the displayed unit normal in the raw
half-bridge. -/
def articleHalfBridgeNormalCoefficient (k σ φ : ℝ) : ℝ :=
  articleBridgeSphereCorrection σ φ +
    (1 / 4 : ℝ) * k * Real.tanh σ * Real.cos (2 * φ)

theorem articleHalfBridgeNormalCoefficient_hasDerivAt_zero_at_edges
    (k σ φ : ℝ) (hφ : φ = Real.pi / 2 ∨ φ = -Real.pi / 2) :
    HasDerivAt (articleHalfBridgeNormalCoefficient k σ) 0 φ := by
  let C : ℝ := (1 / 4 : ℝ) * k * Real.tanh σ
  have hs := articleBridgeSphereCorrection_hasDerivAt σ φ
  have hc := (articleBridgeCosTwo_hasDerivAt φ).const_mul C
  have hD₁ :
      (deriv articleBridgeHalfA φ * Real.cosh σ +
        deriv articleBridgeHalfE φ / Real.cosh σ) = 0 := by
    calc
      _ = deriv (articleBridgeSphereCorrection σ) φ := hs.deriv.symm
      _ = 0 := articleBridgeSphereCorrection_deriv_zero_at_edges σ φ hφ
  have hD₂ : C * (-2 * Real.sin (2 * φ)) = 0 := by
    rw [← articleBridgeCosTwo_deriv φ,
      articleBridgeCosTwo_deriv_zero_at_edges φ hφ]
    ring
  have h := hs.add hc
  rw [hD₁, hD₂] at h
  change HasDerivAt
    (articleBridgeSphereCorrection σ + fun y => C * Real.cos (2 * y)) 0 φ
  simpa only [zero_add] using h

theorem articleHalfBridgeRaw_coord1_factor (a k : ℝ) (B : ℝ → ℝ → ℝ)
    (σ φ : ℝ) :
    (articleHalfBridgeRaw a k B σ φ) 1 =
      Real.sin φ * (a * Real.cosh σ - a ^ 2 * (Real.cosh σ)⁻¹ *
        articleHalfBridgeNormalCoefficient k σ φ) := by
  rw [articleHalfBridgeRaw_coord1]
  unfold articleHalfBridgeNormalCoefficient
  ring

/-- The source's leading factor in the raw half-bridge x-coordinate. -/
def articleHalfBridgeXFactor (a k σ φ : ℝ) : ℝ :=
  a * Real.cosh σ - a ^ 2 * (Real.cosh σ)⁻¹ *
    (articleBridgeSphereCorrection σ φ +
      (1 / 4 : ℝ) * k * Real.tanh σ * Real.cos (2 * φ))

theorem articleHalfBridgeXFactor_hasDerivAt_zero_at_edges
    (a k σ φ : ℝ) (hφ : φ = Real.pi / 2 ∨ φ = -Real.pi / 2) :
    HasDerivAt (articleHalfBridgeXFactor a k σ) 0 φ := by
  let C : ℝ := -a ^ 2 * (Real.cosh σ)⁻¹
  have hcoeff := articleHalfBridgeNormalCoefficient_hasDerivAt_zero_at_edges k σ φ hφ
  have hconst := hasDerivAt_const φ (a * Real.cosh σ)
  have hsum := hconst.add (hcoeff.const_mul C)
  have heq : articleHalfBridgeXFactor a k σ =
      (fun _ : ℝ => a * Real.cosh σ) +
        (fun θ => C * articleHalfBridgeNormalCoefficient k σ θ) := by
    funext θ
    simp [articleHalfBridgeXFactor, articleHalfBridgeNormalCoefficient, C]
    ring
  rw [heq]
  simpa only [zero_add, mul_zero] using hsum

theorem articleHalfBridgeXFactor_eq_dimensionless_correction
    (a k σ φ : ℝ) :
    articleHalfBridgeXFactor a k σ φ =
      a * Real.cosh σ *
        (1 - a * (Real.cosh σ)⁻¹ ^ 2 *
          articleHalfBridgeNormalCoefficient k σ φ) := by
  unfold articleHalfBridgeXFactor articleHalfBridgeNormalCoefficient
  have hc : Real.cosh σ ≠ 0 := (Real.cosh_pos σ).ne'
  field_simp [hc]


theorem articleHalfBridgeRaw_coord1_hasDerivAt_zero_at_edges
    (a k : ℝ) (B : ℝ → ℝ → ℝ) (σ φ : ℝ)
    (hφ : φ = Real.pi / 2 ∨ φ = -Real.pi / 2) :
    HasDerivAt (fun θ : ℝ => (articleHalfBridgeRaw a k B σ θ) 1) 0 φ := by
  have hcos : Real.cos φ = 0 := by
    rcases hφ with hφ | hφ
    · simp [hφ, Real.cos_pi_div_two]
    · simp [hφ, neg_div, Real.cos_neg, Real.cos_pi_div_two]
  have hprod := (Real.hasDerivAt_sin φ).mul
    (articleHalfBridgeXFactor_hasDerivAt_zero_at_edges a k σ φ hφ)
  rw [hcos] at hprod
  simp only [zero_mul, mul_zero, add_zero] at hprod
  have heq : (fun θ : ℝ => (articleHalfBridgeRaw a k B σ θ) 1) =
      fun θ => Real.sin θ * articleHalfBridgeXFactor a k σ θ := by
    funext θ
    exact articleHalfBridgeRaw_coord1_factor a k B σ θ
  rw [heq]
  exact hprod

theorem articleHalfBridgeRaw_coord2_hasDerivAt_zero_at_edges
    (a k : ℝ) (B : ℝ → ℝ → ℝ) (σ φ : ℝ)
    (hB : ContDiff ℝ 1 (fun p : ℝ × ℝ => B p.1 p.2))
    (hNeumann : ∀ y, (fderiv ℝ (fun p : ℝ × ℝ => B p.1 p.2) (0, y)) (1, 0) = 0)
    (hφ : φ = Real.pi / 2 ∨ φ = -Real.pi / 2) :
    HasDerivAt (fun θ : ℝ => (articleHalfBridgeRaw a k B σ θ) 2) 0 φ := by
  have hgraph := articleBridgeMiddleGraph_phi_hasDerivAt_zero a σ φ B hB hNeumann hφ
  have hforce := (articleHalfBridgeNormalCoefficient_hasDerivAt_zero_at_edges
    k σ φ hφ).const_mul (a ^ 2 * Real.tanh σ)
  have hconst := hasDerivAt_const φ (a * σ)
  have hsum := (hconst.add hgraph).add hforce
  have heq : (fun θ : ℝ => (articleHalfBridgeRaw a k B σ θ) 2) =
      (fun _ : ℝ => a * σ) +
        (fun θ => B (a * Real.cosh σ * Real.cos θ)
          (a * Real.cosh σ * Real.sin θ)) +
        (fun θ => (a ^ 2 * Real.tanh σ) * articleHalfBridgeNormalCoefficient k σ θ) := by
    funext θ
    rw [articleHalfBridgeRaw_coord2]
    dsimp
    unfold articleHalfBridgeNormalCoefficient
    rw [show (2 : ℝ) * θ = θ * 2 by ring]
    ring_nf
  rw [heq]
  simpa only [zero_add, add_zero, mul_zero] using hsum


theorem articleHalfBridgeRaw_coord0_factor (a k : ℝ) (B : ℝ → ℝ → ℝ)
    (σ φ : ℝ) :
    (articleHalfBridgeRaw a k B σ φ) 0 =
      Real.cos φ * articleHalfBridgeXFactor a k σ φ := by
  rw [articleHalfBridgeRaw_coord0]
  rfl

theorem articleHalfBridgeRaw_coord0_phi_hasDerivAt_edge
    (a k : ℝ) (B : ℝ → ℝ → ℝ) (σ φ : ℝ)
    (hφ : φ = Real.pi / 2 ∨ φ = -Real.pi / 2) :
    HasDerivAt (fun θ : ℝ => (articleHalfBridgeRaw a k B σ θ) 0)
      (-Real.sin φ * articleHalfBridgeXFactor a k σ φ) φ := by
  have hcos : Real.cos φ = 0 := by
    rcases hφ with hφ | hφ
    · simp [hφ, Real.cos_pi_div_two]
    · simp [hφ, neg_div, Real.cos_neg, Real.cos_pi_div_two]
  have hprod := (Real.hasDerivAt_cos φ).mul
    (articleHalfBridgeXFactor_hasDerivAt_zero_at_edges a k σ φ hφ)
  rw [hcos] at hprod
  simp only [mul_zero, add_zero] at hprod
  have heq : (fun θ : ℝ => (articleHalfBridgeRaw a k B σ θ) 0) =
      fun θ => Real.cos θ * articleHalfBridgeXFactor a k σ θ := by
    funext θ
    exact articleHalfBridgeRaw_coord0_factor a k B σ θ
  rw [heq]
  exact hprod

/-- The actual vector derivative of the raw half-bridge in the angular
direction at an edge. Its two coordinates tangent to `{x=0}` vanish. -/
def articleHalfBridgeRaw_phi_edge_derivative
    (a k : ℝ) (B : ℝ → ℝ → ℝ) (σ φ : ℝ) : ExteriorAmbient :=
  WithLp.toLp 2 ![deriv (fun θ : ℝ => (articleHalfBridgeRaw a k B σ θ) 0) φ, 0, 0]

theorem articleHalfBridgeRaw_phi_hasDerivAt_edge
    (a k : ℝ) (B : ℝ → ℝ → ℝ) (σ φ : ℝ)
    (hB : ContDiff ℝ 1 (fun p : ℝ × ℝ => B p.1 p.2))
    (hNeumann : ∀ y, (fderiv ℝ (fun p : ℝ × ℝ => B p.1 p.2) (0, y)) (1, 0) = 0)
    (hφ : φ = Real.pi / 2 ∨ φ = -Real.pi / 2) :
    HasDerivAt (fun θ : ℝ => articleHalfBridgeRaw a k B σ θ)
      (articleHalfBridgeRaw_phi_edge_derivative a k B σ φ) φ := by
  have h0raw := articleHalfBridgeRaw_coord0_phi_hasDerivAt_edge a k B σ φ hφ
  have h1 := articleHalfBridgeRaw_coord1_hasDerivAt_zero_at_edges a k B σ φ hφ
  have h2 := articleHalfBridgeRaw_coord2_hasDerivAt_zero_at_edges
    a k B σ φ hB hNeumann hφ
  let Y : ℝ → ExteriorAmbient := fun θ => articleHalfBridgeRaw a k B σ θ
  have htuple : HasDerivAt (fun θ => (Y θ).ofLp)
      (articleHalfBridgeRaw_phi_edge_derivative a k B σ φ).ofLp φ := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · change HasDerivAt (fun θ : ℝ => (articleHalfBridgeRaw a k B σ θ) 0)
        (deriv (fun θ : ℝ => (articleHalfBridgeRaw a k B σ θ) 0) φ) φ
      exact h0raw.congr_deriv h0raw.deriv.symm
    · change HasDerivAt (fun θ : ℝ => (articleHalfBridgeRaw a k B σ θ) 1) 0 φ
      exact h1
    · change HasDerivAt (fun θ : ℝ => (articleHalfBridgeRaw a k B σ θ) 2) 0 φ
      exact h2
  have hY := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt φ htuple
  change HasDerivAt Y (articleHalfBridgeRaw_phi_edge_derivative a k B σ φ) φ at hY
  simpa [Y] using hY

theorem articleHalfBridgeRaw_phi_edge_derivative_eq_axis
    (a k : ℝ) (B : ℝ → ℝ → ℝ) (σ φ : ℝ)
    (hφ : φ = Real.pi / 2 ∨ φ = -Real.pi / 2) :
    articleHalfBridgeRaw_phi_edge_derivative a k B σ φ =
      (-Real.sin φ * articleHalfBridgeXFactor a k σ φ) • sphereChartXAxis := by
  have h0 := articleHalfBridgeRaw_coord0_phi_hasDerivAt_edge a k B σ φ hφ
  ext i
  fin_cases i
  · simp [articleHalfBridgeRaw_phi_edge_derivative, sphereChartXAxis,
      EuclideanSpace.single, h0.deriv]
  · simp [articleHalfBridgeRaw_phi_edge_derivative, sphereChartXAxis,
      EuclideanSpace.single]
  · simp [articleHalfBridgeRaw_phi_edge_derivative, sphereChartXAxis,
      EuclideanSpace.single]


/-- On the raw boundary plane, the chart differential sends the normal axis
to the radial direction of the unit sphere. -/
theorem sphereChartDerivative_boundary_axis (Y : ExteriorAmbient)
    (hY0 : Y.ofLp 0 = 0) :
    sphereChartDerivative Y sphereChartXAxis =
      (sphereChartDenom Y)⁻¹ • sphereChart Y := by
  have hinner : inner ℝ Y sphereChartXAxis = 0 := by
    rw [real_inner_comm, PiLp.inner_apply]
    simp [sphereChartXAxis, EuclideanSpace.single, PiLp.single_apply, hY0]
  have hcoord : sphereChartXAxis.ofLp 0 = 1 := by
    simp [sphereChartXAxis, EuclideanSpace.single]
  rw [sphereChartDerivative_apply]
  rw [hinner, hcoord]
  simp only [zero_smul, sub_zero, zero_div, one_div]
  simp [sphereChart, sphereChartNumerator]
  module


end SteklovLean.Realization.Finite


