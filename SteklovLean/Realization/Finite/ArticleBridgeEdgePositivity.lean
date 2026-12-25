module

public import SteklovLean.Realization.Finite.ArticleBridgeEdges
public import SteklovLean.Realization.Finite.ScaledHolderAlgebra

@[expose] public section

/-! Quantitative positivity of the radial factor at the exact half-bridge
edges. This is an article-formula estimate under an explicit bound for the
base trace-free curvature coefficient. -/
noncomputable section
set_option autoImplicit false

namespace SteklovLean.Realization.Finite

/-- The actual second Fréchet derivative of a middle graph, viewed as a
continuous bilinear form on its horizontal coordinates. -/
def articleBridgeMiddleGraphHessian (B : ℝ → ℝ → ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ →L[ℝ] ℝ) :=
  fderiv ℝ (fderiv ℝ (fun z : ℝ × ℝ => B z.1 z.2)) (0, 0)

/-- The trace-free quadratic coefficient of the actual middle-graph second
jet. In the source expansion this is exactly the coefficient multiplying
`(x^2-y^2)/2`; it is not an independent bridge parameter. -/
def articleBridgeMiddleGraphTraceFreeCoefficient (B : ℝ → ℝ → ℝ) : ℝ :=
  (articleBridgeMiddleGraphHessian B (1, 0) (1, 0) -
    articleBridgeMiddleGraphHessian B (0, 1) (0, 1)) / 2

/-- The source's trace-free coefficient is bounded by the actual Hessian
operator norm, with no regularity or extension premise. -/
theorem articleBridgeMiddleGraphTraceFreeCoefficient_abs_le_hessianNorm
    (B : ℝ → ℝ → ℝ) :
    |articleBridgeMiddleGraphTraceFreeCoefficient B| ≤
      ‖articleBridgeMiddleGraphHessian B‖ := by
  let H := articleBridgeMiddleGraphHessian B
  have he₁ : ‖((1, 0) : ℝ × ℝ)‖ = 1 := by norm_num
  have he₂ : ‖((0, 1) : ℝ × ℝ)‖ = 1 := by norm_num
  have hxx : ‖H (1, 0) (1, 0)‖ ≤ ‖H‖ := by
    calc
      ‖H (1, 0) (1, 0)‖ ≤ ‖H (1, 0)‖ * ‖((1, 0) : ℝ × ℝ)‖ :=
        (H (1, 0)).le_opNorm _
      _ ≤ (‖H‖ * ‖((1, 0) : ℝ × ℝ)‖) * ‖((1, 0) : ℝ × ℝ)‖ :=
        mul_le_mul_of_nonneg_right (H.le_opNorm _) (norm_nonneg _)
      _ = ‖H‖ := by rw [he₁]; ring
  have hyy : ‖H (0, 1) (0, 1)‖ ≤ ‖H‖ := by
    calc
      ‖H (0, 1) (0, 1)‖ ≤ ‖H (0, 1)‖ * ‖((0, 1) : ℝ × ℝ)‖ :=
        (H (0, 1)).le_opNorm _
      _ ≤ (‖H‖ * ‖((0, 1) : ℝ × ℝ)‖) * ‖((0, 1) : ℝ × ℝ)‖ :=
        mul_le_mul_of_nonneg_right (H.le_opNorm _) (norm_nonneg _)
      _ = ‖H‖ := by rw [he₂]; ring
  have hxxAbs : |H (1, 0) (1, 0)| ≤ ‖H‖ := by
    simpa only [Real.norm_eq_abs] using hxx
  have hyyAbs : |H (0, 1) (0, 1)| ≤ ‖H‖ := by
    simpa only [Real.norm_eq_abs] using hyy
  change |(H (1, 0) (1, 0) - H (0, 1) (0, 1)) / 2| ≤ ‖H‖
  calc
    |(H (1, 0) (1, 0) - H (0, 1) (0, 1)) / 2| =
        |H (1, 0) (1, 0) - H (0, 1) (0, 1)| / 2 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ (|H (1, 0) (1, 0)| + |H (0, 1) (0, 1)|) / 2 := by
      gcongr
      simpa only [sub_zero, zero_sub, abs_neg] using
        (abs_sub_le (H (1, 0) (1, 0)) 0 (H (0, 1) (0, 1)))
    _ ≤ (‖H‖ + ‖H‖) / 2 := by gcongr
    _ = ‖H‖ := by ring

/-- A genuine order-two scaled-Hölder bound on an open graph disk controls
the actual Hessian at its centre with the exact physical-radius weight. -/
theorem articleBridgeMiddleGraphHessian_weighted_bound_of_memScaledHolder
    (ρ α : ℝ) (B : ℝ → ℝ → ℝ) (hρ : 0 < ρ)
    (hB : ScaledHolder.MemScaledHolder (Metric.ball (0 : ℝ × ℝ) ρ) 2 α ρ
      (fun p : ℝ × ℝ => B p.1 p.2)) :
    ρ ^ 2 * ‖articleBridgeMiddleGraphHessian B‖ ≤
      ScaledHolder.scaledHolderNorm (Metric.ball (0 : ℝ × ℝ) ρ) 2 α ρ
        (fun p : ℝ × ℝ => B p.1 p.2) := by
  let f : (ℝ × ℝ) → ℝ := fun p => B p.1 p.2
  let s : Set (ℝ × ℝ) := Metric.ball (0 : ℝ × ℝ) ρ
  have hzero : (0 : ℝ × ℝ) ∈ s := by
    exact Metric.mem_ball_self hρ
  have hs : UniqueDiffOn ℝ s := Metric.isOpen_ball.uniqueDiffOn
  have hAt : ContDiffAt ℝ 2 f (0, 0) := by
    have hOn := hB.2.2.2.1 (0, 0) hzero
    exact hOn.contDiffAt (Metric.isOpen_ball.mem_nhds hzero)
  have hjet : iteratedFDerivWithin ℝ 2 f s (0, 0) =
      iteratedFDeriv ℝ 2 f (0, 0) :=
    iteratedFDerivWithin_eq_iteratedFDeriv hs hAt hzero
  have hnorm : ‖articleBridgeMiddleGraphHessian B‖ =
      ‖iteratedFDeriv ℝ 2 f (0, 0)‖ := by
    change ‖fderiv ℝ (fderiv ℝ f) (0, 0)‖ = _
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  have hpoint : ENNReal.ofReal ‖articleBridgeMiddleGraphHessian B‖ ≤
      ScaledHolder.eSupNormOn s (iteratedFDerivWithin ℝ 2 f s) := by
    rw [hnorm, ← hjet]
    exact ScaledHolder.ofReal_norm_le_eSupNormOn s
      (iteratedFDerivWithin ℝ 2 f s) (0, 0) hzero
  have hweighted := ScaledHolder.weighted_jet_sup_le_eScaledHolderNorm
    s 2 2 α ρ f (le_refl 2)
  have hcontrol : ENNReal.ofReal (ρ ^ 2) *
      ENNReal.ofReal ‖articleBridgeMiddleGraphHessian B‖ ≤
        ScaledHolder.eScaledHolderNorm s 2 α ρ f := by
    exact (mul_le_mul_of_nonneg_left hpoint zero_le).trans hweighted
  have hfinite : ScaledHolder.eScaledHolderNorm s 2 α ρ f < ⊤ :=
    hB.2.2.2.2
  have hreal := ENNReal.toReal_mono hfinite.ne hcontrol
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg ρ)] at hreal
  have hnormReal :
    (ENNReal.ofReal ‖articleBridgeMiddleGraphHessian B‖).toReal =
        ‖articleBridgeMiddleGraphHessian B‖ :=
    ENNReal.toReal_ofReal (norm_nonneg (articleBridgeMiddleGraphHessian B))
  rw [hnormReal] at hreal
  change ρ ^ 2 * ‖articleBridgeMiddleGraphHessian B‖ ≤
    ScaledHolder.scaledHolderNorm s 2 α ρ f
  exact hreal

/-- The source trace-free curvature coefficient inherits the exact inverse
quadratic-radius bound from the local scaled-Hölder norm of the actual graph. -/
theorem articleBridgeMiddleGraphTraceFreeCoefficient_abs_le_scaledHolderNorm
    (ρ α : ℝ) (B : ℝ → ℝ → ℝ) (hρ : 0 < ρ)
    (hB : ScaledHolder.MemScaledHolder (Metric.ball (0 : ℝ × ℝ) ρ) 2 α ρ
      (fun p : ℝ × ℝ => B p.1 p.2)) :
    |articleBridgeMiddleGraphTraceFreeCoefficient B| ≤
      ScaledHolder.scaledHolderNorm (Metric.ball (0 : ℝ × ℝ) ρ) 2 α ρ
        (fun p : ℝ × ℝ => B p.1 p.2) / ρ ^ 2 := by
  have hH := articleBridgeMiddleGraphHessian_weighted_bound_of_memScaledHolder
    ρ α B hρ hB
  have hH' : ‖articleBridgeMiddleGraphHessian B‖ ≤
      ScaledHolder.scaledHolderNorm (Metric.ball (0 : ℝ × ℝ) ρ) 2 α ρ
        (fun p : ℝ × ℝ => B p.1 p.2) / ρ ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hρ)).2
    nlinarith [hH]
  exact (articleBridgeMiddleGraphTraceFreeCoefficient_abs_le_hessianNorm B).trans hH'

/-- On the same convex disk and physical scale, an actual order-six scaled
class descends to order two. The factor three is the existing source-norm
reduction constant, and the Hölder seminorm is controlled by the true next jet. -/
theorem articleBridgeMiddleGraph_memScaledHolder_order_two_of_order_six
    (ρ α : ℝ) (B : ℝ → ℝ → ℝ)
    (hB : ScaledHolder.MemScaledHolder (Metric.ball (0 : ℝ × ℝ) ρ) 6 α ρ
      (fun p : ℝ × ℝ => B p.1 p.2)) :
    ScaledHolder.MemScaledHolder (Metric.ball (0 : ℝ × ℝ) ρ) 2 α ρ
      (fun p : ℝ × ℝ => B p.1 p.2) := by
  let f : (ℝ × ℝ) → ℝ := fun p => B p.1 p.2
  let s : Set (ℝ × ℝ) := Metric.ball (0 : ℝ × ℝ) ρ
  have hdiam : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 2 * ρ := by
    intro x hx y hy
    have hx' : dist x 0 < ρ := by simpa [s] using hx
    have hy' : dist y 0 < ρ := by simpa [s] using hy
    calc
      dist x y ≤ dist x 0 + dist 0 y := dist_triangle x 0 y
      _ ≤ ρ + ρ := add_le_add hx'.le (by simpa [dist_comm] using hy'.le)
      _ = 2 * ρ := by ring
  have horder := hB.eNorm_lower_order_le_three (by norm_num : 2 < 6)
    (convex_ball (0 : ℝ × ℝ) ρ) Metric.isOpen_ball.uniqueDiffOn hdiam
  have hfinite : ScaledHolder.eScaledHolderNorm s 2 α ρ f < ⊤ :=
    lt_of_le_of_lt horder
      (ENNReal.mul_lt_top (by norm_num : (3 : ENNReal) < ⊤) hB.2.2.2.2)
  change ScaledHolder.MemScaledHolder s 2 α ρ f
  refine ⟨hB.1, hB.2.1, hB.2.2.1, (hB.2.2.2.1).of_le (by norm_num), ?_⟩
  exact hfinite

/-- An actual order-six local scaled-Hölder bound controls the article's
trace-free coefficient by three times that norm divided by the squared disk
radius. -/
theorem articleBridgeMiddleGraphTraceFreeCoefficient_abs_le_scaledHolderNorm_of_order_six
    (ρ α : ℝ) (B : ℝ → ℝ → ℝ) (hρ : 0 < ρ)
    (hB : ScaledHolder.MemScaledHolder (Metric.ball (0 : ℝ × ℝ) ρ) 6 α ρ
      (fun p : ℝ × ℝ => B p.1 p.2)) :
    |articleBridgeMiddleGraphTraceFreeCoefficient B| ≤
      3 * ScaledHolder.scaledHolderNorm (Metric.ball (0 : ℝ × ℝ) ρ) 6 α ρ
        (fun p : ℝ × ℝ => B p.1 p.2) / ρ ^ 2 := by
  have hB₂ := articleBridgeMiddleGraph_memScaledHolder_order_two_of_order_six
    ρ α B hB
  have h₂ := articleBridgeMiddleGraphTraceFreeCoefficient_abs_le_scaledHolderNorm
    ρ α B hρ hB₂
  have hnorm := hB.norm_lower_order_le_three (by norm_num : 2 < 6)
    (convex_ball (0 : ℝ × ℝ) ρ) Metric.isOpen_ball.uniqueDiffOn
    (by
      intro x hx y hy
      have hx' : dist x 0 < ρ := by simpa using hx
      have hy' : dist y 0 < ρ := by simpa using hy
      calc
        dist x y ≤ dist x 0 + dist 0 y := dist_triangle x 0 y
        _ ≤ ρ + ρ := add_le_add hx'.le (by simpa [dist_comm] using hy'.le)
        _ = 2 * ρ := by ring)
  calc
    |articleBridgeMiddleGraphTraceFreeCoefficient B| ≤
        ScaledHolder.scaledHolderNorm (Metric.ball (0 : ℝ × ℝ) ρ) 2 α ρ
          (fun p : ℝ × ℝ => B p.1 p.2) / ρ ^ 2 := h₂
    _ ≤ 3 * ScaledHolder.scaledHolderNorm (Metric.ball (0 : ℝ × ℝ) ρ) 6 α ρ
          (fun p : ℝ × ℝ => B p.1 p.2) / ρ ^ 2 := by
      exact div_le_div_of_nonneg_right (by nlinarith :
        ScaledHolder.scaledHolderNorm (Metric.ball (0 : ℝ × ℝ) ρ) 2 α ρ
            (fun p : ℝ × ℝ => B p.1 p.2) ≤
          3 * ScaledHolder.scaledHolderNorm (Metric.ball (0 : ℝ × ℝ) ρ) 6 α ρ
            (fun p : ℝ × ℝ => B p.1 p.2)) (sq_nonneg ρ)


/-- Uniform bound for the half-neck correction `a(φ)` on the article's closed
half-angle. -/
theorem articleBridgeHalfA_abs_le_half_angle (φ : ℝ)
    (hφ : |φ| ≤ Real.pi / 2) : |articleBridgeHalfA φ| ≤ 3 := by
  have hsin : |Real.sin φ| ≤ 1 := Real.abs_sin_le_one φ
  have hcos : |Real.cos φ| ≤ 1 := Real.abs_cos_le_one φ
  have hproduct : |φ * Real.sin φ| ≤ |φ| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg φ) hsin
  have htriangle : |articleBridgeHalfA φ| ≤ |Real.cos φ| + |φ * Real.sin φ| := by
    unfold articleBridgeHalfA
    calc
      |-Real.cos φ - φ * Real.sin φ| =
          |-Real.cos φ + -(φ * Real.sin φ)| := by rfl
      _ ≤ |-Real.cos φ| + |-(φ * Real.sin φ)| := abs_add_le _ _
      _ = |Real.cos φ| + |φ * Real.sin φ| := by simp [abs_neg]
  have hπ : Real.pi / 2 ≤ 2 := by linarith [Real.pi_le_four]
  calc
    |articleBridgeHalfA φ| ≤ |Real.cos φ| + |φ * Real.sin φ| := htriangle
    _ ≤ 1 + |φ| := add_le_add hcos hproduct
    _ ≤ 3 := by linarith

/-- Uniform bound for the article's second angular correction on the closed
half-angle. -/
theorem articleBridgeHalfE_abs_le_half_angle (φ : ℝ)
    (hφ : |φ| ≤ Real.pi / 2) : |articleBridgeHalfE φ| ≤ 7 := by
  have hφlower := (abs_le.mp hφ).1
  have hφupper := (abs_le.mp hφ).2
  have hφsq : φ ^ 2 ≤ (Real.pi / 2) ^ 2 := by nlinarith
  have hπsq : Real.pi ^ 2 ≤ 16 := by
    have hleft : 0 ≤ 4 - Real.pi := by linarith [Real.pi_le_four]
    have hright : 0 ≤ 4 + Real.pi := by linarith [Real.pi_pos]
    nlinarith [mul_nonneg hleft hright]
  let C : ℝ := 3 / 2 + Real.pi ^ 2 / 8 - φ ^ 2 / 2
  have hCnonneg : 0 ≤ C := by
    dsimp [C]
    nlinarith [hφsq]
  have hCle : C ≤ 7 / 2 := by
    dsimp [C]
    nlinarith [hπsq, sq_nonneg φ]
  have hfirst : |C * Real.cos φ| ≤ 7 / 2 := by
    rw [abs_mul, abs_of_nonneg hCnonneg]
    calc
      C * |Real.cos φ| ≤ C * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one φ) hCnonneg
      _ = C := by ring
      _ ≤ 7 / 2 := hCle
  have hsecond : |(3 / 2 : ℝ) * φ * Real.sin φ| ≤ 3 := by
    have hprod : |(3 / 2 : ℝ) * φ * Real.sin φ| =
        (3 / 2 : ℝ) * |φ| * |Real.sin φ| := by
      rw [abs_mul, abs_mul]
      norm_num
    rw [hprod]
    calc
      (3 / 2 : ℝ) * |φ| * |Real.sin φ| ≤ (3 / 2 : ℝ) * |φ| * 1 := by
        exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_one φ)
          (mul_nonneg (by norm_num) (abs_nonneg φ))
      _ ≤ (3 / 2 : ℝ) * (Real.pi / 2) := by
        have hmul := mul_le_mul_of_nonneg_left hφ (by norm_num : 0 ≤ (3 / 2 : ℝ))
        nlinarith
      _ ≤ 3 := by nlinarith [Real.pi_le_four]
  have hformula : articleBridgeHalfE φ = C * Real.cos φ +
      (3 / 2 : ℝ) * φ * Real.sin φ := by
    dsimp [C, articleBridgeHalfE]
  calc
    |articleBridgeHalfE φ| ≤ |C * Real.cos φ| +
        |(3 / 2 : ℝ) * φ * Real.sin φ| := by
      rw [hformula]
      exact abs_add_le _ _
    _ ≤ 7 := by linarith [hfirst, hsecond]

/-- On the whole article half-angle, the normal correction is bounded by the
two explicit angular estimates and a uniform curvature bound. -/
theorem articleHalfBridgeNormalCoefficient_abs_le_half_angle
    (k σ φ K : ℝ) (hK : |k| ≤ K) (hφ : |φ| ≤ Real.pi / 2) :
    |articleHalfBridgeNormalCoefficient k σ φ| ≤
      3 * Real.cosh σ + 7 * (Real.cosh σ)⁻¹ + K / 4 := by
  have hA := articleBridgeHalfA_abs_le_half_angle φ hφ
  have hE := articleBridgeHalfE_abs_le_half_angle φ hφ
  have hc : 0 < Real.cosh σ := Real.cosh_pos σ
  have hAterm : |articleBridgeHalfA φ * Real.cosh σ| ≤
      3 * Real.cosh σ := by
    rw [abs_mul, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_right hA hc.le
  have hEterm : |articleBridgeHalfE φ / Real.cosh σ| ≤
      7 / Real.cosh σ := by
    rw [abs_div, abs_of_pos hc]
    exact div_le_div_of_nonneg_right hE hc.le
  have hsphere : |articleBridgeSphereCorrection σ φ| ≤
      3 * Real.cosh σ + 7 / Real.cosh σ := by
    unfold articleBridgeSphereCorrection
    calc
      |articleBridgeHalfA φ * Real.cosh σ +
          articleBridgeHalfE φ / Real.cosh σ| ≤
          |articleBridgeHalfA φ * Real.cosh σ| +
            |articleBridgeHalfE φ / Real.cosh σ| := abs_add_le _ _
      _ ≤ 3 * Real.cosh σ + 7 / Real.cosh σ := add_le_add hAterm hEterm
  have hKnonneg : 0 ≤ K := le_trans (abs_nonneg k) hK
  have hcurvature : |(1 / 4 : ℝ) * k * Real.tanh σ * Real.cos (2 * φ)| ≤
      K / 4 := by
    have hrewrite :
        |(1 / 4 : ℝ) * k * Real.tanh σ * Real.cos (2 * φ)| =
          (1 / 4 : ℝ) * |k| *
            (|Real.tanh σ| * |Real.cos (2 * φ)|) := by
      rw [abs_mul, abs_mul, abs_mul]
      norm_num
      ring
    have htanh : |Real.tanh σ| ≤ 1 := (Real.abs_tanh_lt_one σ).le
    have hcos : |Real.cos (2 * φ)| ≤ 1 := Real.abs_cos_le_one (2 * φ)
    have hproduct : |Real.tanh σ| * |Real.cos (2 * φ)| ≤ 1 := by
      calc
        |Real.tanh σ| * |Real.cos (2 * φ)| ≤ 1 * 1 :=
          mul_le_mul htanh hcos (abs_nonneg _) (by norm_num)
        _ = 1 := by ring
    have hscale : 0 ≤ (1 / 4 : ℝ) * |k| := by positivity
    rw [hrewrite]
    calc
      (1 / 4 : ℝ) * |k| *
          (|Real.tanh σ| * |Real.cos (2 * φ)|) ≤
          (1 / 4 : ℝ) * |k| * 1 :=
        mul_le_mul_of_nonneg_left hproduct hscale
      _ = (1 / 4 : ℝ) * |k| := by ring
      _ ≤ (1 / 4 : ℝ) * K :=
        mul_le_mul_of_nonneg_left hK (by norm_num)
      _ = K / 4 := by ring
  unfold articleHalfBridgeNormalCoefficient
  calc
    |articleBridgeSphereCorrection σ φ +
        (1 / 4 : ℝ) * k * Real.tanh σ * Real.cos (2 * φ)| ≤
        |articleBridgeSphereCorrection σ φ| +
          |(1 / 4 : ℝ) * k * Real.tanh σ * Real.cos (2 * φ)| := abs_add_le _ _
    _ ≤ (3 * Real.cosh σ + 7 / Real.cosh σ) + K / 4 :=
      add_le_add hsphere hcurvature
    _ = 3 * Real.cosh σ + 7 * (Real.cosh σ)⁻¹ + K / 4 := by
      have hcne : Real.cosh σ ≠ 0 := hc.ne'
      field_simp [hcne]

/-- The normalized correction has the following uniform bound throughout
the article half-angle. -/
theorem articleHalfBridge_half_angle_dimensionless_correction_le
    (a k σ φ K : ℝ) (ha : 0 < a) (hK : |k| ≤ K)
    (hφ : |φ| ≤ Real.pi / 2) :
    a * (Real.cosh σ)⁻¹ ^ 2 *
      |articleHalfBridgeNormalCoefficient k σ φ| ≤ a * (10 + K / 4) := by
  let s : ℝ := (Real.cosh σ)⁻¹
  have hc : 0 < Real.cosh σ := Real.cosh_pos σ
  have hs : 0 < s := by simp [s, hc]
  have hsle : s ≤ 1 := by
    dsimp [s]
    exact (inv_le_one₀ hc).2 (Real.one_le_cosh σ)
  have hKnonneg : 0 ≤ K := le_trans (abs_nonneg k) hK
  have hcoef : |articleHalfBridgeNormalCoefficient k σ φ| ≤
      3 * Real.cosh σ + 7 * s + K / 4 := by
    simpa [s] using
      articleHalfBridgeNormalCoefficient_abs_le_half_angle k σ φ K hK hφ
  have hs2c : s ^ 2 * Real.cosh σ = s := by
    dsimp [s]
    field_simp [hc.ne']
  have hs2 : s ^ 2 ≤ 1 := by nlinarith [sq_nonneg (s - 1)]
  have hs3 : s ^ 3 ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hs2 hs.le
    have hmul' : s ^ 3 ≤ s := by
      calc
        s ^ 3 = s * s ^ 2 := by ring
        _ ≤ s * 1 := hmul
        _ = s := by ring
    exact hmul'.trans hsle
  have hpoly : 3 * s + 7 * s ^ 3 + (K / 4) * s ^ 2 ≤ 10 + K / 4 := by
    have h1 : 3 * s ≤ 3 := by nlinarith
    have h2 : 7 * s ^ 3 ≤ 7 := by nlinarith
    have h3 : (K / 4) * s ^ 2 ≤ K / 4 := by
      calc
        (K / 4) * s ^ 2 ≤ (K / 4) * 1 :=
          mul_le_mul_of_nonneg_left hs2 (by positivity : 0 ≤ K / 4)
        _ = K / 4 := by ring
    linarith
  have hnorm : a * s ^ 2 *
      (3 * Real.cosh σ + 7 * s + K / 4) =
      a * (3 * s + 7 * s ^ 3 + (K / 4) * s ^ 2) := by
    calc
      _ = a * (3 * (s ^ 2 * Real.cosh σ) + 7 * s ^ 3 +
          (K / 4) * s ^ 2) := by ring
      _ = _ := by rw [hs2c]
  calc
    a * (Real.cosh σ)⁻¹ ^ 2 *
        |articleHalfBridgeNormalCoefficient k σ φ| =
        a * s ^ 2 * |articleHalfBridgeNormalCoefficient k σ φ| := by rfl
    _ ≤ a * s ^ 2 * (3 * Real.cosh σ + 7 * s + K / 4) := by
      exact mul_le_mul_of_nonneg_left hcoef (mul_nonneg ha.le (sq_nonneg s))
    _ = a * (3 * s + 7 * s ^ 3 + (K / 4) * s ^ 2) := hnorm
    _ ≤ a * (10 + K / 4) := mul_le_mul_of_nonneg_left hpoly ha.le


end SteklovLean.Realization.Finite


