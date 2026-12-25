module

public import Mathlib.Analysis.Normed.Module.Normalize
public import SteklovLean.Realization.Finite.FiniteBoundaryCapping

@[expose] public section

/-! Radial extension of arbitrary circle homeomorphisms, including the
continuity argument at the center of the literal complex disk. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology NormedSpace
namespace SteklovLean.Realization.Finite

def nonzeroCircleDirection (z : {z : ℂ // z ≠ 0}) : Circle :=
  ⟨NormedSpace.normalize (z : ℂ), by
    change NormedSpace.normalize (z : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    simpa only [Metric.mem_sphere, dist_zero_right] using norm_normalize z.2⟩

theorem nonzeroCircleDirection_continuous : Continuous nonzeroCircleDirection := by
  apply Continuous.subtype_mk
  exact ((continuous_norm.comp continuous_subtype_val).inv₀
    (fun z => by
      change ‖(z : ℂ)‖ ≠ 0
      exact norm_ne_zero_iff.mpr z.2)).smul continuous_subtype_val

def circleRadialExtension (e : Circle ≃ₜ Circle) (z : ℂ) : ℂ :=
  if h : z = 0 then 0 else ‖z‖ • (e (nonzeroCircleDirection ⟨z, h⟩) : ℂ)

@[simp] theorem circleRadialExtension_zero (e : Circle ≃ₜ Circle) :
    circleRadialExtension e 0 = 0 := by simp [circleRadialExtension]

@[simp] theorem circleRadialExtension_norm (e : Circle ≃ₜ Circle) (z : ℂ) :
    ‖circleRadialExtension e z‖ = ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  · simp only [circleRadialExtension, dif_neg hz, norm_smul, Real.norm_eq_abs,
      abs_norm, Circle.norm_coe, mul_one]

theorem circleRadialExtension_ne_zero (e : Circle ≃ₜ Circle) {z : ℂ} (hz : z ≠ 0) :
    circleRadialExtension e z ≠ 0 := by
  intro h
  have := circleRadialExtension_norm e z
  rw [h, norm_zero] at this
  exact hz (norm_eq_zero.mp this.symm)

/-- The central continuity estimate is exact: the radial extension preserves
norm, regardless of the angular modulus of continuity. -/
theorem circleRadialExtension_continuous (e : Circle ≃ₜ Circle) :
    Continuous (circleRadialExtension e) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, ?_⟩
    intro w hw
    simpa only [circleRadialExtension_zero, dist_zero_right,
      circleRadialExtension_norm] using hw
  · have hc : ContinuousOn (circleRadialExtension e) {z : ℂ | z ≠ 0} := by
      rw [continuousOn_iff_continuous_restrict]
      have he : (fun z : {z : ℂ // z ≠ 0} => circleRadialExtension e z) =
          fun z : {z : ℂ // z ≠ 0} => ‖(z : ℂ)‖ • (e (nonzeroCircleDirection z) : ℂ) := by
        funext z
        exact dif_neg z.2
      change Continuous (fun z : {z : ℂ // z ≠ 0} => circleRadialExtension e z)
      rw [he]
      exact (continuous_norm.comp continuous_subtype_val).smul
        (continuous_subtype_val.comp (e.continuous.comp nonzeroCircleDirection_continuous))
    exact hc.continuousAt ((isClosed_singleton.isOpen_compl : IsOpen ({0} : Set ℂ)ᶜ).mem_nhds hz)

theorem nonzeroCircleDirection_radial (e : Circle ≃ₜ Circle) (z : ℂ) (hz : z ≠ 0) :
    nonzeroCircleDirection ⟨circleRadialExtension e z, circleRadialExtension_ne_zero e hz⟩ =
      e (nonzeroCircleDirection ⟨z, hz⟩) := by
  apply Subtype.ext
  change NormedSpace.normalize (circleRadialExtension e z) = _
  rw [circleRadialExtension, dif_neg hz,
    normalize_smul_of_pos (norm_pos_iff.mpr hz)]
  exact normalize_eq_self_of_norm_eq_one (Circle.norm_coe _)

theorem circleRadialExtension_inverse (e : Circle ≃ₜ Circle) (z : ℂ) :
    circleRadialExtension e.symm (circleRadialExtension e z) = z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [circleRadialExtension, dif_neg (circleRadialExtension_ne_zero e hz),
      circleRadialExtension_norm, nonzeroCircleDirection_radial e z hz, e.symm_apply_apply]
    change ‖z‖ • NormedSpace.normalize z = z
    exact norm_smul_normalize z


/-- In particular it extends to the LITERAL closed unit disk. -/
def circleDiskExtension (e : Circle ≃ₜ Circle) : BoundaryCapDisk ≃ₜ BoundaryCapDisk where
  toFun z := ⟨circleRadialExtension e z, by
    simpa only [Metric.mem_closedBall, dist_zero_right, circleRadialExtension_norm] using z.2⟩
  invFun z := ⟨circleRadialExtension e.symm z, by
    simpa only [Metric.mem_closedBall, dist_zero_right, circleRadialExtension_norm] using z.2⟩
  left_inv z := Subtype.ext (circleRadialExtension_inverse e z)
  right_inv z := Subtype.ext (circleRadialExtension_inverse e.symm z)
  continuous_toFun := ((circleRadialExtension_continuous e).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((circleRadialExtension_continuous e.symm).comp continuous_subtype_val).subtype_mk _

/-- Extension has exactly the prescribed boundary values, not merely a
homotopic or conjugate circle action. -/
@[simp] theorem circleDiskExtension_boundary (e : Circle ≃ₜ Circle) (θ : Circle) :
    circleDiskExtension e (capDiskBoundary θ) = capDiskBoundary (e θ) := by
  apply Subtype.ext
  change circleRadialExtension e (θ : ℂ) = (e θ : ℂ)
  rw [circleRadialExtension, dif_neg θ.coe_ne_zero, Circle.norm_coe, one_smul]
  congr 2
  apply Subtype.ext
  change NormedSpace.normalize (θ : ℂ) = (θ : ℂ)
  exact normalize_eq_self_of_norm_eq_one (Circle.norm_coe θ)

end SteklovLean.Realization.Finite


