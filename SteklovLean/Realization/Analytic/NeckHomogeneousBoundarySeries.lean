module

public import SteklovLean.Realization.Analytic.NeckHomogeneousC0Series

@[expose] public section

/-! # Actual endpoint restrictions of the uniformly reconstructed heights
The boundary identity is a convergent higher harmonic series. Its equality
with the prescribed data's high projection remains a Fourier reconstruction
step, separate from this actual restriction map.
-/
open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder

def cylinderEndpoint {S : ℝ} (hS : 0 < S) (right : Bool) : Set.Icc (-S) S :=
  if right then ⟨S, by linarith, le_rfl⟩ else ⟨-S, le_rfl, by linarith⟩

def continuousCylinderBoundaryCLM {S : ℝ} (hS : 0 < S) (right : Bool) :
    C(AngularCylinder S, ℝ) →L[ℝ] C(AddCircle (2 * Real.pi), ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun θ => f (cylinderEndpoint hS right, θ),
        f.continuous.comp (continuous_const.prodMk continuous_id)⟩
      map_add' := by intro f g; ext θ; rfl
      map_smul' := by intro c f; ext θ; rfl }
    1 (fun f => by
      change ‖(⟨fun θ => f (cylinderEndpoint hS right, θ), _⟩ : C(AddCircle (2 * Real.pi), ℝ))‖ ≤ 1 * ‖f‖
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr (fun θ => f.norm_coe_le_norm _))

theorem norm_continuousCylinderBoundaryCLM_le {S : ℝ} (hS : 0 < S) (right : Bool) :
    ‖continuousCylinderBoundaryCLM hS right‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  change ‖(⟨fun θ => f (cylinderEndpoint hS right, θ), _⟩ : C(AddCircle (2 * Real.pi), ℝ))‖ ≤ 1 * ‖f‖
  rw [one_mul]
  exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr (fun θ => f.norm_coe_le_norm _)

def circleC2HigherBoundaryTerm {α : ℝ≥0} (f : CircleC2Jet α) (sine : Bool) (k : ℕ) :
    C(AddCircle (2 * Real.pi), ℝ) :=
  ⟨fun θ => circleC2RealCoefficient f sine (k + 2) * realAngularMode (2 * Real.pi) sine ((k + 2 : ℕ) : ℤ) θ,
    (continuous_realAngularMode sine _).const_mul _⟩

theorem continuousCylinderBoundaryCLM_homogeneousTerm {S : ℝ} (hS : 0 < S) {α : ℝ≥0}
    (f g : CircleC2Jet α) (sine right : Bool) (k : ℕ) :
    continuousCylinderBoundaryCLM hS right (homogeneousHigherTerm (S := S) f g sine k) =
      circleC2HigherBoundaryTerm (if right then g else f) sine k := by
  apply ContinuousMap.ext
  intro θ
  cases right
  · change harmonicDirichlet (k + 2) S (circleC2RealCoefficient f sine (k + 2))
      (circleC2RealCoefficient g sine (k + 2)) sine (-S, θ) = _
    exact harmonicDirichlet_left (by omega) hS _ _ _ _
  · change harmonicDirichlet (k + 2) S (circleC2RealCoefficient f sine (k + 2))
      (circleC2RealCoefficient g sine (k + 2)) sine (S, θ) = _
    exact harmonicDirichlet_right (by omega) hS _ _ _ _

theorem hasSum_homogeneousHigherBoundary {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (hα : (α : ℝ) ≤ 1)
    (f g : CircleC2Jet α) (sine right : Bool) :
    HasSum (circleC2HigherBoundaryTerm (if right then g else f) sine)
      (continuousCylinderBoundaryCLM hS right (homogeneousHigherSum S f g sine)) := by
  have hs := (continuousCylinderBoundaryCLM hS right).hasSum (hasSum_homogeneousHigherTerm hS hα f g sine)
  simpa only [continuousCylinderBoundaryCLM_homogeneousTerm] using hs

theorem homogeneousHigherSum_boundary {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (hα : (α : ℝ) ≤ 1)
    (f g : CircleC2Jet α) (sine right : Bool) :
    continuousCylinderBoundaryCLM hS right (homogeneousHigherSum S f g sine) =
      ∑' k, circleC2HigherBoundaryTerm (if right then g else f) sine k :=
  (hasSum_homogeneousHigherBoundary hS hα f g sine right).tsum_eq.symm

def homogeneousHigherSumAll (S : ℝ) {α : ℝ≥0} (f g : CircleC2Jet α) : C(AngularCylinder S, ℝ) :=
  homogeneousHigherSum S f g false + homogeneousHigherSum S f g true

theorem homogeneousHigherSumAll_boundary {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (hα : (α : ℝ) ≤ 1)
    (f g : CircleC2Jet α) (right : Bool) :
    continuousCylinderBoundaryCLM hS right (homogeneousHigherSumAll S f g) =
      (∑' k, circleC2HigherBoundaryTerm (if right then g else f) false k) +
        (∑' k, circleC2HigherBoundaryTerm (if right then g else f) true k) := by
  rw [homogeneousHigherSumAll, map_add, homogeneousHigherSum_boundary hS hα, homogeneousHigherSum_boundary hS hα]


end Steklov.Realization.Analytic.Neck
