module

public import SteklovLean.Realization.Analytic.Holder.CircleLocalParametricDerivative
public import SteklovLean.Realization.Analytic.NeckC2HolderJet
public import SteklovLean.Realization.Analytic.NeckWeakPairing

@[expose] public section

/-! # Actual angular moments of arbitrary compatible finite-neck jets
No modal ODE or differentiability of a constant continuation at endpoints is
assumed. Interior derivatives follow from the genuine radial coordinates.
-/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic.Neck
open Holder MeasureTheory Set
local instance localInstance_2f7406e2_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def neckAngularMomentSourceCLM (S : ℝ) (α : ℝ≥0) (sine : Bool) (n : ℤ) :
    Source (AngularCylinder S) α →L[ℝ] Source (Icc (-S) S) α :=
  angularAverageCLM AddCircle.haarAddCircle (realAngularMode (2 * Real.pi) sine n)
    (continuous_realAngularMode sine n) (abs_realAngularMode_le_one sine n) α


def neckMomentContinuation {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (q : Source (AngularCylinder S) α) (sine : Bool) (n : ℤ) : ℝ → ℝ :=
  intervalExtension (show -S ≤ S by linarith) (values (neckAngularMomentSourceCLM S α sine n q))

theorem continuous_neckMomentContinuation {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (q : Source (AngularCylinder S) α) (sine : Bool) (n : ℤ) : Continuous (neckMomentContinuation hS q sine n) :=
  continuous_intervalExtension _ _

theorem neckMomentContinuation_on_interval {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (q : Source (AngularCylinder S) α) (sine : Bool) (n : ℤ) (t : Icc (-S) S) :
    neckMomentContinuation hS q sine n t.val = angularMoment (2 * Real.pi) (fun θ => values q (t,θ)) sine n :=
  intervalExtension_on_interval _ _ t

theorem hasDerivAt_neckMomentContinuation {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (u v : Source (AngularCylinder S) α) (h : (u,v) ∈ neckRadialCompatibleSubmodule hS α)
    (sine : Bool) (n : ℤ) {t : ℝ} (ht : t ∈ Ioo (-S) S) :
    HasDerivAt (neckMomentContinuation hS u sine n) (neckMomentContinuation hS v sine n t) t := by
  let F := fun x θ => realAngularMode (2 * Real.pi) sine n θ *
    continuedCylinderMap hS (sourceToContinuousCLM α u) x θ
  let G := fun x θ => realAngularMode (2 * Real.pi) sine n θ *
    continuedCylinderMap hS (sourceToContinuousCLM α v) x θ
  have hF : Continuous (Function.uncurry F) :=
    ((continuous_realAngularMode sine n).comp continuous_snd).mul (continuous_continuedCylinderMap hS _)
  have hG : Continuous (Function.uncurry G) :=
    ((continuous_realAngularMode sine n).comp continuous_snd).mul (continuous_continuedCylinderMap hS _)
  change HasDerivAt (fun x => ∫ θ, F x θ ∂AddCircle.haarAddCircle)
    (∫ θ, G t θ ∂AddCircle.haarAddCircle) t
  apply hasDerivAt_circleIntegral_of_continuousOn isOpen_Ioo hF.continuousOn hG.continuousOn _ ht
  intro θ x hx
  have hd := (neckRadialCompatible_hasDerivWithinAt hS u v h ⟨x,hx.1.le,hx.2.le⟩ θ).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)
  change HasDerivAt (fun y => realAngularMode (2 * Real.pi) sine n θ*neckRadialExtension hS u θ y)
    (realAngularMode (2 * Real.pi) sine n θ*neckRadialExtension hS v θ x) x
  convert! hd.const_mul (realAngularMode (2 * Real.pi) sine n θ) using 1
  rw [show neckRadialExtension hS v θ x = values v (⟨x,hx.1.le,hx.2.le⟩,θ) from
    intervalExtension_on_interval _ _ ⟨x,hx.1.le,hx.2.le⟩]

theorem neckC2HolderJet_moment_first {S : ℝ} {hS : 0 ≤ S} {α : ℝ≥0}
    (U : NeckC2HolderJet hS α) (sine : Bool) (n : ℤ) {t : ℝ} (ht : t ∈ Ioo (-S) S) :
    HasDerivAt (neckMomentContinuation hS U.val.1 sine n)
      (neckMomentContinuation hS U.val.2.1 sine n t) t :=
  hasDerivAt_neckMomentContinuation hS _ _ ((mem_neckC2JetSubmodule_iff hS U.val).mp U.property).1 sine n ht

theorem neckC2HolderJet_moment_second {S : ℝ} {hS : 0 ≤ S} {α : ℝ≥0}
    (U : NeckC2HolderJet hS α) (sine : Bool) (n : ℤ) {t : ℝ} (ht : t ∈ Ioo (-S) S) :
    HasDerivAt (neckMomentContinuation hS U.val.2.1 sine n)
      (neckMomentContinuation hS U.val.2.2.2.1 sine n t) t :=
  hasDerivAt_neckMomentContinuation hS _ _ ((mem_neckC2JetSubmodule_iff hS U.val).mp U.property).2.1 sine n ht

end Steklov.Realization.Analytic.Neck
