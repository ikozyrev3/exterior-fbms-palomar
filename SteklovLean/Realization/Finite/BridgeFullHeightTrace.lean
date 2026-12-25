module

public import SteklovLean.Realization.Finite.BridgeFullInverse
public import SteklovLean.Realization.Finite.BridgeRadialProfile

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite.ScaledHolder
end SteklovLean.Realization.Finite.ScaledHolder

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder
set_option maxHeartbeats 1800000


theorem full_signed_height {a k t sign : ℝ} (hs : |sign| = 1)
    (B : ℝ → ℝ → ℝ) {x : ℂ} (hx : 0 < ‖x‖) :
    articleFullBridgeMap a k B (sign*t,x.arg) 2 =
      B (a*Real.cosh (sign*t)*Real.cos x.arg) (a*Real.cosh (sign*t)*Real.sin x.arg) +
        sign*(a*t + 1/4*(sign*k)*a^2*Real.tanh t^2*harmonic x) := by
  rw [harmonic_angle hx]
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hs with h | h <;>
    simp [h,articleFullBridgeMap,articleBridgeCatenoid_coord0,articleBridgeCatenoid_coord1,
      articleBridgeCatenoid_coord2,articleBridgeNormal_coord2,Real.tanh_eq_sinh_div_cosh] <;> ring

theorem full_signed_radius (a k t sign : ℝ) (hs : |sign| = 1) (φ : Real.Angle) :
    articleFullBridgeRadialCoefficient a k (sign*t) φ =
      articleFullBridgeRadialCoefficient a (sign*k) t φ := by
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hs with h | h <;>
    simp [h,radial_reflect]

end SteklovLean.Realization.Finite.BridgeScale


