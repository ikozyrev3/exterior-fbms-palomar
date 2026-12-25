module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import SteklovLean.Realization.Finite.ArticleBridgeEdgeMonotonicity
public import SteklovLean.Realization.Finite.ArticleBridgeEdgePositivity

@[expose] public section

/-! The exact corrected radius is increasing along every fixed angular ray
of the half bridge on a sufficiently far waist-exterior interval. -/

noncomputable section
open Set Topology

namespace SteklovLean.Realization.Finite


/-- The derivative of the literal corrected horizontal radius along any
fixed angular ray. The sphere correction and the `k` term are both retained
exactly. -/
theorem articleHalfBridgeRawHorizontalRadius_tail_deriv_eq
    (a k σ φ : ℝ) :
    deriv (fun s : ℝ => articleHalfBridgeRawHorizontalRadius a k s φ) σ =
      a * Real.sinh σ + a ^ 2 *
        (2 * articleBridgeHalfE φ * (Real.sinh σ / Real.cosh σ ^ 3) -
          (k / 4) * Real.cos (2 * φ) *
            ((Real.cosh σ ^ 2 - 2 * Real.sinh σ ^ 2) / Real.cosh σ ^ 3)) := by
  have hc : Real.cosh σ ≠ 0 := (Real.cosh_pos σ).ne'
  have hsech : HasDerivAt (fun s : ℝ => 1 / Real.cosh s ^ 2)
      (-2 * Real.sinh σ / Real.cosh σ ^ 3) σ := by
    have hcoshSq := (Real.hasDerivAt_cosh σ).pow 2
    have hq := (hasDerivAt_const σ (1 : ℝ)).div hcoshSq (pow_ne_zero 2 hc)
    have hq' : HasDerivAt (fun s : ℝ => 1 / Real.cosh s ^ 2)
        (-2 * Real.sinh σ / Real.cosh σ ^ 3) σ := by
      apply hq.congr_deriv
      norm_num
      field_simp [hc]
    exact hq'
  have hRdiff : DifferentiableAt ℝ
      (fun s : ℝ => Real.sinh s / Real.cosh s ^ 2) σ :=
    Real.differentiableAt_sinh.div (Real.differentiableAt_cosh.pow 2)
      (pow_ne_zero 2 hc)
  have hratio : HasDerivAt (fun s : ℝ => Real.sinh s / Real.cosh s ^ 2)
      ((Real.cosh σ ^ 2 - 2 * Real.sinh σ ^ 2) / Real.cosh σ ^ 3) σ := by
    have h := hRdiff.hasDerivAt
    rw [articleHalfBridge_deriv_sinh_div_cosh_sq] at h
    exact h
  let A : ℝ := a ^ 2 * articleBridgeHalfA φ
  let E : ℝ := a ^ 2 * articleBridgeHalfE φ
  let K : ℝ := a ^ 2 * (k / 4) * Real.cos (2 * φ)
  have hfun : (fun s : ℝ => articleHalfBridgeRawHorizontalRadius a k s φ) =
      (fun s : ℝ => a * Real.cosh s - A -
        E * (1 / Real.cosh s ^ 2) - K * (Real.sinh s / Real.cosh s ^ 2)) := by
    funext s
    dsimp [A, E, K]
    unfold articleHalfBridgeRawHorizontalRadius articleBridgeSphereCorrection
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [(Real.cosh_pos s).ne']
    ring
  have hA : HasDerivAt (fun _ : ℝ => A) 0 σ := hasDerivAt_const σ A
  have hE := hsech.const_mul E
  have hK := hratio.const_mul K
  have hderiv : HasDerivAt
      (fun s : ℝ => a * Real.cosh s - A -
        E * (1 / Real.cosh s ^ 2) - K * (Real.sinh s / Real.cosh s ^ 2))
      (a * Real.sinh σ - 0 -
        E * (-2 * Real.sinh σ / Real.cosh σ ^ 3) -
        K * ((Real.cosh σ ^ 2 - 2 * Real.sinh σ ^ 2) / Real.cosh σ ^ 3)) σ := by
    exact (((Real.hasDerivAt_cosh σ).const_mul a).sub hA).sub hE |>.sub hK
  rw [hfun]
  convert hderiv.deriv using 1
  dsimp [A, E, K]
  ring

/-- Uniform derivative control throughout the full closed half-angle. This
extends the edge estimate to every literal angular ray, with the source
correction bounded by its exact half-angle formula. -/
theorem articleHalfBridgeRawHorizontalRadius_tail_deriv_deviation_abs_le
    (a k σ φ : ℝ)
    (hφ : φ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2)) :
    |deriv (fun s : ℝ => articleHalfBridgeRawHorizontalRadius a k s φ) σ -
        a * Real.sinh σ| ≤ a ^ 2 * (14 + 3 * |k| / 4) := by
  rw [articleHalfBridgeRawHorizontalRadius_tail_deriv_eq]
  rcases hφ with ⟨hφlower, hφupper⟩
  have hφabs : |φ| ≤ Real.pi / 2 := (abs_le).2
    ⟨by simpa [neg_div] using hφlower, hφupper⟩
  have hE : |articleBridgeHalfE φ| ≤ 7 :=
    articleBridgeHalfE_abs_le_half_angle φ hφabs
  have hcpos : 0 < Real.cosh σ := Real.cosh_pos σ
  have hcge : 1 ≤ Real.cosh σ := Real.one_le_cosh σ
  have hsinh : |Real.sinh σ| ≤ Real.cosh σ := by
    rw [Real.abs_sinh]
    calc
      Real.sinh |σ| ≤ Real.cosh |σ| := (Real.sinh_lt_cosh |σ|).le
      _ = Real.cosh σ := by simp
  have hfirst : |Real.sinh σ / Real.cosh σ ^ 3| ≤ 1 := by
    rw [abs_div, abs_of_pos (pow_pos hcpos 3)]
    apply (div_le_one (pow_pos hcpos 3)).2
    have hcoshCube : Real.cosh σ ≤ Real.cosh σ ^ 3 := by
      nlinarith [sq_nonneg (Real.cosh σ)]
    exact hsinh.trans hcoshCube
  have hsecond :
      |(Real.cosh σ ^ 2 - 2 * Real.sinh σ ^ 2) / Real.cosh σ ^ 3| ≤ 3 :=
    articleHalfBridge_sinh_cosh_ratio_deriv_abs_le σ
  have hcos : |Real.cos (2 * φ)| ≤ 1 := Real.abs_cos_le_one _
  have hEterm :
      |2 * articleBridgeHalfE φ * (Real.sinh σ / Real.cosh σ ^ 3)| ≤ 14 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      2 * |articleBridgeHalfE φ| * |Real.sinh σ / Real.cosh σ ^ 3| ≤
          2 * 7 * 1 := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left hE (by norm_num)) hfirst
              (by positivity) (by norm_num)
      _ = 14 := by norm_num
  have hKterm :
      |(k / 4) * Real.cos (2 * φ) *
          ((Real.cosh σ ^ 2 - 2 * Real.sinh σ ^ 2) / Real.cosh σ ^ 3)| ≤
        3 * |k| / 4 := by
    have hk0 : 0 ≤ |k| / 4 := by positivity
    rw [abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    calc
      |k| / 4 * |Real.cos (2 * φ)| *
          |(Real.cosh σ ^ 2 - 2 * Real.sinh σ ^ 2) / Real.cosh σ ^ 3| ≤
        |k| / 4 * 1 * 3 := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hcos hk0) hsecond
            (abs_nonneg _) (by positivity)
      _ = 3 * |k| / 4 := by ring
  have hsum :
      |2 * articleBridgeHalfE φ * (Real.sinh σ / Real.cosh σ ^ 3) -
          (k / 4) * Real.cos (2 * φ) *
            ((Real.cosh σ ^ 2 - 2 * Real.sinh σ ^ 2) / Real.cosh σ ^ 3)| ≤
        14 + 3 * |k| / 4 := by
    calc
      _ ≤ |2 * articleBridgeHalfE φ * (Real.sinh σ / Real.cosh σ ^ 3)| +
          |(k / 4) * Real.cos (2 * φ) *
            ((Real.cosh σ ^ 2 - 2 * Real.sinh σ ^ 2) / Real.cosh σ ^ 3)| :=
        abs_sub _ _
      _ ≤ 14 + 3 * |k| / 4 := add_le_add hEterm hKterm
  rw [show (a * Real.sinh σ + a ^ 2 *
      (2 * articleBridgeHalfE φ * (Real.sinh σ / Real.cosh σ ^ 3) -
        (k / 4) * Real.cos (2 * φ) *
          ((Real.cosh σ ^ 2 - 2 * Real.sinh σ ^ 2) / Real.cosh σ ^ 3)) -
      a * Real.sinh σ) = a ^ 2 *
      (2 * articleBridgeHalfE φ * (Real.sinh σ / Real.cosh σ ^ 3) -
        (k / 4) * Real.cos (2 * φ) *
          ((Real.cosh σ ^ 2 - 2 * Real.sinh σ ^ 2) / Real.cosh σ ^ 3)) by ring]
  rw [abs_mul, abs_of_nonneg (sq_nonneg a)]
  exact mul_le_mul_of_nonneg_left hsum (sq_nonneg a)


/-- Uniformly on the source half-angle, the exact corrected horizontal
radius differs from the catenoid radius by a waist-squared amount. Both
angular coefficients and the actual curvature correction are retained. -/
theorem articleHalfBridgeRawHorizontalRadius_tail_deviation_abs_le
    (a k σ φ : ℝ) (hφ : |φ| ≤ Real.pi / 2) :
    |articleHalfBridgeRawHorizontalRadius a k σ φ - a * Real.cosh σ| ≤
      a ^ 2 * (10 + |k| / 4) := by
  have hA := articleBridgeHalfA_abs_le_half_angle φ hφ
  have hE := articleBridgeHalfE_abs_le_half_angle φ hφ
  have hc : 0 < Real.cosh σ := Real.cosh_pos σ
  have hEterm : |articleBridgeHalfE φ / Real.cosh σ ^ 2| ≤ 7 := by
    rw [abs_div, abs_of_pos (pow_pos hc 2)]
    apply (div_le_iff₀ (pow_pos hc 2)).2
    have hcSq : 1 ≤ Real.cosh σ ^ 2 := by
      nlinarith [Real.one_le_cosh σ]
    nlinarith
  have hratio : |Real.tanh σ| / Real.cosh σ ≤ 1 := by
    apply (div_le_one hc).2
    have ht : |Real.tanh σ| ≤ 1 := (Real.abs_tanh_lt_one σ).le
    exact ht.trans (Real.one_le_cosh σ)
  have hcurvature :
      |(k / 4) * Real.tanh σ / Real.cosh σ * Real.cos (2 * φ)| ≤
        |k| / 4 := by
    rw [abs_mul, abs_div, abs_mul, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hc]
    have ht : |Real.tanh σ| / Real.cosh σ ≤ 1 := hratio
    have hcos : |Real.cos (2 * φ)| ≤ 1 := Real.abs_cos_le_one _
    have hcoef : 0 ≤ |k| / 4 := by positivity
    calc
      |k| / 4 * |Real.tanh σ| / Real.cosh σ * |Real.cos (2 * φ)| =
          (|k| / 4 * (|Real.tanh σ| / Real.cosh σ)) *
            |Real.cos (2 * φ)| := by rw [mul_div_assoc]
      _ ≤ (|k| / 4 * 1) * |Real.cos (2 * φ)| := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ht hcoef) (abs_nonneg _)
      _ ≤ (|k| / 4 * 1) * 1 :=
        mul_le_mul_of_nonneg_left hcos (by positivity)
      _ = |k| / 4 := by ring
  have hsum :
      |articleBridgeHalfA φ + articleBridgeHalfE φ / Real.cosh σ ^ 2 +
          (k / 4) * Real.tanh σ / Real.cosh σ * Real.cos (2 * φ)| ≤
        10 + |k| / 4 := by
    calc
      _ ≤ |articleBridgeHalfA φ +
            articleBridgeHalfE φ / Real.cosh σ ^ 2| +
          |(k / 4) * Real.tanh σ / Real.cosh σ * Real.cos (2 * φ)| :=
        abs_add_le _ _
      _ ≤ (|articleBridgeHalfA φ| +
            |articleBridgeHalfE φ / Real.cosh σ ^ 2|) + |k| / 4 :=
        add_le_add (abs_add_le _ _) hcurvature
      _ ≤ 10 + |k| / 4 := by linarith
  have hformula :
      articleHalfBridgeRawHorizontalRadius a k σ φ - a * Real.cosh σ =
        -a ^ 2 * (articleBridgeHalfA φ +
          articleBridgeHalfE φ / Real.cosh σ ^ 2 +
          (k / 4) * Real.tanh σ / Real.cosh σ * Real.cos (2 * φ)) := by
    unfold articleHalfBridgeRawHorizontalRadius articleBridgeSphereCorrection
    field_simp [(Real.cosh_pos σ).ne']
    ring
  rw [hformula, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg a)]
  exact mul_le_mul_of_nonneg_left hsum (sq_nonneg a)


set_option maxHeartbeats 1000000

/-- Joint continuity of the literal raw half-bridge formula. The graph input
is kept as an actual function on the Euclidean base; the chart coefficients,
the catenoid, and the normal are assembled from their displayed formulas. -/
theorem articleHalfBridgeRaw_continuous_joint
    (a k : ℝ) (B : ℝ → ℝ → ℝ)
    (hB : Continuous (fun p : ℝ × ℝ => B p.1 p.2)) :
    Continuous (fun p : ℝ × ℝ => articleHalfBridgeRaw a k B p.1 p.2) := by
  let C : ℝ × ℝ → ExteriorAmbient := fun p =>
    (a * Real.cosh p.1 * Real.Angle.cos (p.2 : Real.Angle)) •
        EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      (a * Real.cosh p.1 * Real.Angle.sin (p.2 : Real.Angle)) •
        EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      (a * p.1) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  let N : ℝ × ℝ → ExteriorAmbient := fun p =>
    (-(Real.cosh p.1)⁻¹ * Real.Angle.cos (p.2 : Real.Angle)) •
        EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      (-(Real.cosh p.1)⁻¹ * Real.Angle.sin (p.2 : Real.Angle)) •
        EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      Real.tanh p.1 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hangle : Continuous (fun p : ℝ × ℝ => (p.2 : Real.Angle)) :=
    Real.Angle.continuous_coe.comp continuous_snd
  have hcos : Continuous (fun p : ℝ × ℝ =>
      Real.Angle.cos (p.2 : Real.Angle)) := Real.Angle.continuous_cos.comp hangle
  have hsin : Continuous (fun p : ℝ × ℝ =>
      Real.Angle.sin (p.2 : Real.Angle)) := Real.Angle.continuous_sin.comp hangle
  have hcosh : Continuous (fun p : ℝ × ℝ => Real.cosh p.1) :=
    Real.continuous_cosh.comp continuous_fst
  have hcoshInv : Continuous (fun p : ℝ × ℝ => (Real.cosh p.1)⁻¹) :=
    hcosh.inv₀ (fun p => (Real.cosh_pos p.1).ne')
  have hC0 : Continuous (fun p : ℝ × ℝ =>
      a * Real.cosh p.1 * Real.Angle.cos (p.2 : Real.Angle)) :=
    (continuous_const.mul hcosh).mul hcos
  have hC1 : Continuous (fun p : ℝ × ℝ =>
      a * Real.cosh p.1 * Real.Angle.sin (p.2 : Real.Angle)) :=
    (continuous_const.mul hcosh).mul hsin
  have hC2 : Continuous (fun p : ℝ × ℝ => a * p.1) :=
    continuous_const.mul continuous_fst
  have hCterm0 : Continuous (fun p : ℝ × ℝ =>
      (a * Real.cosh p.1 * Real.Angle.cos (p.2 : Real.Angle)) •
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : ExteriorAmbient)) :=
    hC0.smul continuous_const
  have hCterm1 : Continuous (fun p : ℝ × ℝ =>
      (a * Real.cosh p.1 * Real.Angle.sin (p.2 : Real.Angle)) •
        (EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : ExteriorAmbient)) :=
    hC1.smul continuous_const
  have hCterm2 : Continuous (fun p : ℝ × ℝ =>
      (a * p.1) • (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : ExteriorAmbient)) :=
    hC2.smul continuous_const
  have hC : Continuous C := (hCterm0.add hCterm1).add hCterm2
  have hN0 : Continuous (fun p : ℝ × ℝ =>
      -(Real.cosh p.1)⁻¹ * Real.Angle.cos (p.2 : Real.Angle)) :=
    hcoshInv.neg.mul hcos
  have hN1 : Continuous (fun p : ℝ × ℝ =>
      -(Real.cosh p.1)⁻¹ * Real.Angle.sin (p.2 : Real.Angle)) :=
    hcoshInv.neg.mul hsin
  have hN2 : Continuous (fun p : ℝ × ℝ => Real.tanh p.1) := by
    have hsinh : Continuous (fun p : ℝ × ℝ => Real.sinh p.1) :=
      Real.continuous_sinh.comp continuous_fst
    have hdiv := hsinh.div hcosh (fun p => (Real.cosh_pos p.1).ne')
    convert hdiv using 1
    ext p
    rw [Real.tanh_eq_sinh_div_cosh]
    rfl
  have hNterm0 : Continuous (fun p : ℝ × ℝ =>
      (-(Real.cosh p.1)⁻¹ * Real.Angle.cos (p.2 : Real.Angle)) •
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : ExteriorAmbient)) :=
    hN0.smul continuous_const
  have hNterm1 : Continuous (fun p : ℝ × ℝ =>
      (-(Real.cosh p.1)⁻¹ * Real.Angle.sin (p.2 : Real.Angle)) •
        (EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : ExteriorAmbient)) :=
    hN1.smul continuous_const
  have hNterm2 : Continuous (fun p : ℝ × ℝ =>
      Real.tanh p.1 • (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : ExteriorAmbient)) :=
    hN2.smul continuous_const
  have hN : Continuous N := (hNterm0.add hNterm1).add hNterm2
  have hC0' : Continuous (fun p : ℝ × ℝ => C p 0) := by
    simpa [C] using hC0
  have hC1' : Continuous (fun p : ℝ × ℝ => C p 1) := by
    simpa [C] using hC1
  have hgraph : Continuous (fun p : ℝ × ℝ => B (C p 0) (C p 1)) :=
    hB.comp (hC0'.prodMk hC1')
  have hhalfA : Continuous (fun p : ℝ × ℝ => articleBridgeHalfA p.2) := by
    unfold articleBridgeHalfA
    fun_prop
  have hhalfE : Continuous (fun p : ℝ × ℝ => articleBridgeHalfE p.2) := by
    unfold articleBridgeHalfE
    fun_prop
  have hcorrectionBase : Continuous
      (fun p : ℝ × ℝ => articleBridgeSphereCorrection p.1 p.2) := by
    change Continuous (fun p : ℝ × ℝ =>
      articleBridgeHalfA p.2 * Real.cosh p.1 +
        articleBridgeHalfE p.2 / Real.cosh p.1)
    exact (hhalfA.mul hcosh).add
      (hhalfE.div hcosh (fun p => (Real.cosh_pos p.1).ne'))
  have hcorrectionTerm : Continuous (fun p : ℝ × ℝ =>
      (1 / 4 : ℝ) * k * Real.tanh p.1 * Real.cos (2 * p.2)) := by
    have hcosDouble : Continuous (fun p : ℝ × ℝ => Real.cos (2 * p.2)) := by
      fun_prop
    have hscaledTanh : Continuous (fun p : ℝ × ℝ =>
        (1 / 4 : ℝ) * k * Real.tanh p.1) := continuous_const.mul hN2
    exact hscaledTanh.mul hcosDouble
  have hcorrection : Continuous (fun p : ℝ × ℝ =>
      a ^ 2 * (articleBridgeSphereCorrection p.1 p.2 +
        (1 / 4 : ℝ) * k * Real.tanh p.1 * Real.cos (2 * p.2))) :=
    continuous_const.mul (hcorrectionBase.add hcorrectionTerm)
  have hformula : (fun p : ℝ × ℝ => articleHalfBridgeRaw a k B p.1 p.2) =
      (fun p => C p + B (C p 0) (C p 1) •
        EuclideanSpace.single (2 : Fin 3) (1 : ℝ) +
        (a ^ 2 * (articleBridgeSphereCorrection p.1 p.2 +
          (1 / 4 : ℝ) * k * Real.tanh p.1 * Real.cos (2 * p.2))) • N p) := by
    funext p
    rfl
  rw [hformula]
  exact (hC.add (hgraph.smul continuous_const)).add (hcorrection.smul hN)

set_option maxHeartbeats 4000000


set_option maxHeartbeats 200000

end SteklovLean.Realization.Finite


