module

public import SteklovLean.Realization.Finite.ArticleBridgeEdges
public import SteklovLean.Realization.Finite.BridgeForceHarmonic

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
set_option maxHeartbeats 1400000

def forceVector (χ : ℝ → ℝ) (a b c σ φ : ℝ) : ExteriorAmbient :=
  forceHeight χ a b c σ φ • articleBridgeNormal σ φ

def forcedHalf (χ : ℝ → ℝ) (a k c : ℝ) (B : ℝ → ℝ → ℝ) (σ φ : ℝ) :=
  articleHalfBridgeRaw a k B σ φ + forceVector χ a 0 c σ φ

def forcedFactor (χ : ℝ → ℝ) (a k c σ φ : ℝ) :=
  articleHalfBridgeXFactor a k σ φ - forceHeight χ a 0 c σ φ / Real.cosh σ

theorem forced_first (χ : ℝ → ℝ) (a k c : ℝ) (B : ℝ → ℝ → ℝ) (σ φ : ℝ) :
    forcedHalf χ a k c B σ φ 0 = Real.cos φ * forcedFactor χ a k c σ φ := by
  simp [forcedHalf,forceVector,articleHalfBridgeRaw_coord0,forcedFactor,articleHalfBridgeXFactor]
  ring

theorem normal_edge (σ φ : ℝ) (hφ : φ = Real.pi/2 ∨ φ = -Real.pi/2) :
    HasDerivAt (fun θ : ℝ => articleBridgeNormal σ θ)
      ((Real.sin φ / Real.cosh σ) • sphereChartXAxis) φ := by
  have h0 := (((Real.hasDerivAt_cos φ).const_mul (-(Real.cosh σ)⁻¹)).smul_const
    (EuclideanSpace.single (0 : Fin 3) (1:ℝ)))
  have h1 := (((Real.hasDerivAt_sin φ).const_mul (-(Real.cosh σ)⁻¹)).smul_const
    (EuclideanSpace.single (1 : Fin 3) (1:ℝ)))
  simp only [articleBridgeNormal,Real.Angle.cos_coe,Real.Angle.sin_coe]
  apply ((h0.add h1).add_const (Real.tanh σ • (EuclideanSpace.single (2 : Fin 3) (1:ℝ)))).congr_deriv
  have hh : Real.cos φ = 0 := by rcases hφ with rfl | rfl <;> simp [neg_div]
  rw [hh,mul_zero,zero_smul,add_zero,neg_mul_neg,mul_comm,← div_eq_mul_inv]
  rfl

theorem forced_angular (χ : ℝ → ℝ) (a k c : ℝ) (B : ℝ → ℝ → ℝ) (σ φ : ℝ)
    (hB : ContDiff ℝ 1 (fun p : ℝ × ℝ => B p.1 p.2))
    (hN : ∀ y, (fderiv ℝ (fun p : ℝ × ℝ => B p.1 p.2) (0, y)) (1, 0) = 0)
    (hφ : φ = Real.pi/2 ∨ φ = -Real.pi/2) :
    HasDerivAt (forcedHalf χ a k c B σ)
      ((-Real.sin φ * forcedFactor χ a k c σ φ) • sphereChartXAxis) φ := by
  have h := articleHalfBridgeRaw_phi_hasDerivAt_edge a k B σ φ hB hN hφ
  rw [articleHalfBridgeRaw_phi_edge_derivative_eq_axis a k B σ φ hφ] at h
  apply (h.add ((force_half_neumann χ a c σ φ hφ).smul (normal_edge σ φ hφ))).congr_deriv
  simp only [zero_smul,add_zero,smul_smul,← add_smul]
  congr 1
  unfold forcedFactor
  ring


end SteklovLean.Realization.Finite.BridgeScale


