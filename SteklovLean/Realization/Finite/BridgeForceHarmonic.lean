module

public import SteklovLean.Realization.Finite.BridgeForceODE

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
set_option maxHeartbeats 1200000

def forceAngle (a b c φ : ℝ) := 4*Real.pi*a*(b*Real.cos φ+c*Real.sin φ)

def forceHeight (χ : ℝ → ℝ) (a b c σ φ : ℝ) :=
  forceW χ σ * forceAngle a b c φ

theorem force_half_formula (χ : ℝ → ℝ) (a c σ φ : ℝ) :
    forceHeight χ a 0 c σ φ =
      2*Real.pi*a*c*(2*forceW χ σ)*Real.sin φ := by
  unfold forceHeight forceAngle
  ring

theorem force_angle_deriv (a b c φ : ℝ) :
    HasDerivAt (forceAngle a b c) (forceAngle a c (-b) φ) φ := by
  apply ((((Real.hasDerivAt_cos φ).const_mul b).add
    ((Real.hasDerivAt_sin φ).const_mul c)).const_mul (4*Real.pi*a)).congr_deriv
  unfold forceAngle
  ring

theorem force_height_smooth {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (a b c : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => forceHeight χ a b c z.1 z.2) := by
  have hw := force_W_smooth hc
  unfold forceHeight forceAngle
  fun_prop


theorem force_half_neumann (χ : ℝ → ℝ) (a c σ φ : ℝ)
    (hφ : φ = Real.pi/2 ∨ φ = -Real.pi/2) :
    HasDerivAt (forceHeight χ a 0 c σ) 0 φ := by
  apply ((force_angle_deriv a 0 c φ).const_mul (forceW χ σ)).congr_deriv
  rcases hφ with rfl | rfl <;> simp [forceAngle,neg_div]

end SteklovLean.Realization.Finite.BridgeScale


