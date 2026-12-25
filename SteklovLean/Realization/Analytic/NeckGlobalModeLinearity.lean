module

public import SteklovLean.Realization.Analytic.NeckAngularModes

@[expose] public section

/-! # Global linearity of the actual continued scalar mode construction
The chosen constant continuation and variation-of-parameters integrals are
linear on the whole real line, not only on the closed neck. This permits
actual derivative linearity at the endpoints without added trace assumptions.
-/

open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder

theorem modeSourcePrimitive_add {f q r : ℝ → ℝ} (hf : Continuous f)
    (hq : Continuous q) (hr : Continuous r) (t : ℝ) :
    modeSourcePrimitive f (fun x => q x + r x) t =
      modeSourcePrimitive f q t + modeSourcePrimitive f r t := by
  simp only [modeSourcePrimitive, mul_add]
  exact intervalIntegral.integral_add ((hf.mul hq).intervalIntegrable _ _)
    ((hf.mul hr).intervalIntegrable _ _)

theorem modeSourcePrimitive_const_mul (f q : ℝ → ℝ) (c t : ℝ) :
    modeSourcePrimitive f (fun x => c * q x) t = c * modeSourcePrimitive f q t := by
  simp only [modeSourcePrimitive, mul_left_comm (f _) c, intervalIntegral.integral_const_mul]

theorem modeParticular_add (k : ℝ) {q r : ℝ → ℝ} (hq : Continuous q) (hr : Continuous r) (t : ℝ) :
    modeParticular k (fun x => q x + r x) t = modeParticular k q t + modeParticular k r t := by
  unfold modeParticular
  rw [modeSourcePrimitive_add (contDiff_two_modeDecaying k).continuous hq hr,
    modeSourcePrimitive_add (contDiff_two_modeGrowing k).continuous hq hr]
  ring

theorem modeParticular_const_mul (k : ℝ) (q : ℝ → ℝ) (c t : ℝ) :
    modeParticular k (fun x => c * q x) t = c * modeParticular k q t := by
  unfold modeParticular
  rw [modeSourcePrimitive_const_mul, modeSourcePrimitive_const_mul]
  ring

theorem finiteModeSolution_add_global (k : ℝ) {S : ℝ} (hS : 0 ≤ S)
    {q r : Set.Icc (-S) S → ℝ} (hq : Continuous q) (hr : Continuous r) (t : ℝ) :
    finiteModeSolution k hS (fun x => q x + r x) 0 0 t =
      finiteModeSolution k hS q 0 0 t + finiteModeSolution k hS r 0 0 t := by
  have hp (x : ℝ) : finiteModeParticular k hS (fun y => q y + r y) x =
      finiteModeParticular k hS q x + finiteModeParticular k hS r x :=
    modeParticular_add k (continuous_extendNeckSource hS hq) (continuous_extendNeckSource hS hr) x
  simp only [finiteModeSolution, hp, sub_zero, modeDirichlet, modeLeftCoefficient, modeRightCoefficient]
  ring

theorem finiteModeSolution_const_mul_global (k : ℝ) {S : ℝ} (hS : 0 ≤ S)
    (q : Set.Icc (-S) S → ℝ) (c t : ℝ) :
    finiteModeSolution k hS (fun x => c * q x) 0 0 t = c * finiteModeSolution k hS q 0 0 t := by
  have hp (x : ℝ) : finiteModeParticular k hS (fun y => c * q y) x =
      c * finiteModeParticular k hS q x := modeParticular_const_mul k (extendNeckSource hS q) c x
  simp only [finiteModeSolution, hp, sub_zero, modeDirichlet, modeLeftCoefficient, modeRightCoefficient]
  ring

theorem angularSourceCoefficient_add {S : ℝ} {α : ℝ≥0} (q r : AngularSource S α)
    (sine : Bool) (n : ℕ) :
    angularSourceCoefficient (q + r) sine n = angularSourceCoefficient q sine n + angularSourceCoefficient r sine n := by
  cases sine <;> simp [angularSourceCoefficient, map_add]

theorem angularSourceCoefficient_smul {S : ℝ} {α : ℝ≥0} (q : AngularSource S α)
    (c : ℝ) (sine : Bool) (n : ℕ) :
    angularSourceCoefficient (c • q) sine n = c • angularSourceCoefficient q sine n := by
  cases sine <;> simp [angularSourceCoefficient, map_smul]

theorem angularParticularMode_add_global {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (q r : AngularSource S α) (sine : Bool) (n : ℕ) :
    angularParticularMode hS (q + r) sine n =
      fun t => angularParticularMode hS q sine n t + angularParticularMode hS r sine n t := by
  funext t
  unfold angularParticularMode
  rw [angularSourceCoefficient_add]
  exact finiteModeSolution_add_global _ hS (values (angularSourceCoefficient q sine n)).continuous
    (values (angularSourceCoefficient r sine n)).continuous t

theorem angularParticularMode_smul_global {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (q : AngularSource S α) (c : ℝ) (sine : Bool) (n : ℕ) :
    angularParticularMode hS (c • q) sine n = fun t => c * angularParticularMode hS q sine n t := by
  funext t
  unfold angularParticularMode
  rw [angularSourceCoefficient_smul]
  exact finiteModeSolution_const_mul_global _ hS (values (angularSourceCoefficient q sine n)) c t

end Steklov.Realization.Analytic.Neck
