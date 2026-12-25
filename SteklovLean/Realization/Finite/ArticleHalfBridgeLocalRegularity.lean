module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import SteklovLean.Realization.Finite.ArticleBridgeDefinitions
public import SteklovLean.Realization.Finite.ScaledHolderNorm

@[expose] public section

/-! Local smoothness transfer for the article's actual half bridge. The middle
graph is evaluated at the literal catenoid horizontal coordinates, and the
spherical chart is applied to the literal raw map. -/

noncomputable section
namespace SteklovLean.Realization.Finite

/-- Real-angle lift of the exact raw half-bridge formula. -/
def articleHalfBridgeRawLift (a k : ℝ) (B : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ExteriorAmbient :=
  articleHalfBridgeRaw a k (fun x y => B (x, y)) p.1 p.2


/-- The raw half-bridge formula is `Cⁿ` for every `n≤6` at every sample
whose actual catenoid horizontal point lies strictly inside the original
open disk of the order-six middle-graph class. -/
theorem articleHalfBridgeRawLift_contDiffAt_of_le_six
    (n : ℕ) (hn : n ≤ 6) (a k σ φ ρ α : ℝ) (B : ℝ × ℝ → ℝ)
    (ha : 0 ≤ a) (hRadius : a * Real.cosh σ < ρ)
    (hB : ScaledHolder.MemScaledHolder (Metric.ball (0 : ℝ × ℝ) ρ) 6 α ρ B) :
    ContDiffAt ℝ n (articleHalfBridgeRawLift a k B) (σ, φ) := by
  let P : ℝ × ℝ → ℝ × ℝ := fun p =>
    (a * Real.cosh p.1 * Real.cos p.2, a * Real.cosh p.1 * Real.sin p.2)
  let C : ℝ × ℝ → ExteriorAmbient := fun p =>
    articleBridgeCatenoid a p.1 (p.2 : Real.Angle)
  let N : ℝ × ℝ → ExteriorAmbient := fun p =>
    articleBridgeNormal p.1 (p.2 : Real.Angle)
  let S : ℝ × ℝ → ℝ := fun p => articleBridgeSphereCorrection p.1 p.2
  let Q : ℝ × ℝ → ℝ := fun p => a ^ 2 *
    (S p + (1 / 4 : ℝ) * k * Real.tanh p.1 * Real.cos (2 * p.2))
  have hscale : 0 ≤ a * Real.cosh σ := mul_nonneg ha (Real.cosh_pos σ).le
  have hPnorm : ‖P (σ, φ)‖ ≤ a * Real.cosh σ := by
    apply norm_prod_le_iff.mpr
    constructor
    · change ‖a * Real.cosh σ * Real.cos φ‖ ≤ a * Real.cosh σ
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hscale]
      calc
        a * Real.cosh σ * |Real.cos φ| ≤ a * Real.cosh σ * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one φ) hscale
        _ = a * Real.cosh σ := by ring
    · change ‖a * Real.cosh σ * Real.sin φ‖ ≤ a * Real.cosh σ
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hscale]
      calc
        a * Real.cosh σ * |Real.sin φ| ≤ a * Real.cosh σ * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one φ) hscale
        _ = a * Real.cosh σ := by ring
  have hPmem : P (σ, φ) ∈ Metric.ball (0 : ℝ × ℝ) ρ := by
    rw [Metric.mem_ball, dist_eq_norm]
    simpa only [sub_zero] using lt_of_le_of_lt hPnorm hRadius
  have hBAt : ContDiffAt ℝ n B (P (σ, φ)) := by
    have hBOn : ContDiffOn ℝ 6 B (Metric.ball (0 : ℝ × ℝ) ρ) := hB.2.2.2.1
    exact (hBOn.contDiffAt (Metric.isOpen_ball.mem_nhds hPmem)).of_le
      (by exact_mod_cast hn)
  have hPcd : ContDiffAt ℝ n P (σ, φ) := by
    dsimp [P]
    fun_prop
  have hGraph : ContDiffAt ℝ n (fun p : ℝ × ℝ => B (P p)) (σ, φ) := by
    simpa [Function.comp_def] using hBAt.comp (σ, φ) hPcd
  have hCcoords : ContDiffAt ℝ n (fun p : ℝ × ℝ =>
      ![a * Real.cosh p.1 * Real.cos p.2,
        a * Real.cosh p.1 * Real.sin p.2, a * p.1]) (σ, φ) := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i <;> dsimp <;> fun_prop
  have hCeq : C = fun p : ℝ × ℝ =>
      WithLp.toLp 2 (![a * Real.cosh p.1 * Real.cos p.2,
        a * Real.cosh p.1 * Real.sin p.2, a * p.1] : Fin 3 → ℝ) := by
    funext p
    ext i
    fin_cases i <;> simp [C, articleBridgeCatenoid,
      Real.Angle.cos_coe, Real.Angle.sin_coe]
  have hC : ContDiffAt ℝ n C (σ, φ) := by
    rw [hCeq]
    exact (PiLp.contDiff_toLp (p := 2)).contDiffAt.comp (σ, φ) hCcoords
  have hfst : ContDiffAt ℝ n (fun p : ℝ × ℝ => p.1) (σ, φ) := by fun_prop
  have hsnd : ContDiffAt ℝ n (fun p : ℝ × ℝ => p.2) (σ, φ) := by fun_prop
  have hcosh : ContDiffAt ℝ n (fun p : ℝ × ℝ => Real.cosh p.1) (σ, φ) :=
    Real.contDiff_cosh.contDiffAt.comp (σ, φ) hfst
  have hsinh : ContDiffAt ℝ n (fun p : ℝ × ℝ => Real.sinh p.1) (σ, φ) :=
    Real.contDiff_sinh.contDiffAt.comp (σ, φ) hfst
  have hcos : ContDiffAt ℝ n (fun p : ℝ × ℝ => Real.cos p.2) (σ, φ) :=
    Real.contDiff_cos.contDiffAt.comp (σ, φ) hsnd
  have hsin : ContDiffAt ℝ n (fun p : ℝ × ℝ => Real.sin p.2) (σ, φ) :=
    Real.contDiff_sin.contDiffAt.comp (σ, φ) hsnd
  have htanExpr : ContDiffAt ℝ n
      (fun p : ℝ × ℝ => Real.sinh p.1 / Real.cosh p.1) (σ, φ) :=
    hsinh.div hcosh (Real.cosh_pos σ).ne'
  have hTanEq : (fun p : ℝ × ℝ => Real.tanh p.1) =
      fun p => Real.sinh p.1 / Real.cosh p.1 := by
    funext p
    exact Real.tanh_eq_sinh_div_cosh p.1
  have htan : ContDiffAt ℝ n (fun p : ℝ × ℝ => Real.tanh p.1) (σ, φ) := by
    rw [hTanEq]
    exact htanExpr
  have hInv : ContDiffAt ℝ n
      (fun p : ℝ × ℝ => (Real.cosh p.1)⁻¹) (σ, φ) :=
    hcosh.inv (Real.cosh_pos σ).ne'
  have hNcoords : ContDiffAt ℝ n (fun p : ℝ × ℝ =>
      ![-(Real.cosh p.1)⁻¹ * Real.cos p.2,
        -(Real.cosh p.1)⁻¹ * Real.sin p.2, Real.tanh p.1]) (σ, φ) := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · dsimp
      simpa using (hInv.mul hcos).neg
    · dsimp
      simpa using (hInv.mul hsin).neg
    · dsimp
      exact htan
  have hNeq : N = fun p : ℝ × ℝ =>
      WithLp.toLp 2 (![ -(Real.cosh p.1)⁻¹ * Real.cos p.2,
        -(Real.cosh p.1)⁻¹ * Real.sin p.2, Real.tanh p.1] : Fin 3 → ℝ) := by
    funext p
    ext i
    fin_cases i <;> simp [N, articleBridgeNormal,
      Real.Angle.cos_coe, Real.Angle.sin_coe]
  have hN : ContDiffAt ℝ n N (σ, φ) := by
    rw [hNeq]
    exact (PiLp.contDiff_toLp (p := 2)).contDiffAt.comp (σ, φ) hNcoords
  have hA : ContDiffAt ℝ n (fun p : ℝ × ℝ => articleBridgeHalfA p.2) (σ, φ) := by
    dsimp [articleBridgeHalfA]
    fun_prop
  have hE : ContDiffAt ℝ n (fun p : ℝ × ℝ => articleBridgeHalfE p.2) (σ, φ) := by
    dsimp [articleBridgeHalfE]
    fun_prop
  have hS : ContDiffAt ℝ n S (σ, φ) := by
    dsimp [S, articleBridgeSphereCorrection]
    exact (hA.mul hcosh).add (hE.div hcosh (Real.cosh_pos σ).ne')
  have hcos2 : ContDiffAt ℝ n
      (fun p : ℝ × ℝ => Real.cos (2 * p.2)) (σ, φ) := by fun_prop
  have hconst : ContDiffAt ℝ n (fun _ : ℝ × ℝ => (1 / 4 : ℝ) * k) (σ, φ) :=
    contDiffAt_const
  have hQ : ContDiffAt ℝ n Q (σ, φ) := by
    dsimp [Q]
    exact contDiffAt_const.mul
      (hS.add ((hconst.mul htan).mul hcos2))
  have hformula : articleHalfBridgeRawLift a k B =
      (fun p : ℝ × ℝ => C p + B (P p) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) +
        Q p • N p) := by
    funext p
    ext i
    fin_cases i <;>
      simp [articleHalfBridgeRawLift, articleHalfBridgeRaw, C, P, Q, N, S,
        articleBridgeCatenoid_coord0, articleBridgeCatenoid_coord1,
        articleBridgeNormal_coord0, articleBridgeNormal_coord1,
        articleBridgeNormal_coord2, articleBridgeVerticalAxis_coord0,
        articleBridgeVerticalAxis_coord1, articleBridgeVerticalAxis_coord2]
  rw [hformula]
  exact (hC.add (hGraph.smul_const _)).add (hQ.smul hN)


end SteklovLean.Realization.Finite


