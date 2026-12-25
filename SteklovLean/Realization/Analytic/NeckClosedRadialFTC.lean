module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.TransferInstance
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.Real.Pi.Bounds
public import SteklovLean.Realization.Analytic.NeckAngularC0

@[expose] public section

/-! Closed-cylinder radial integral identities require derivatives only in the physical interior. -/
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Set MeasureTheory

/-- Continuity supplies both endpoints; the derivative is required only on the open interval. -/
theorem closedInterval_integral_of_interior_derivative {a b : ℝ} (_hab : a ≤ b)
    (F G : C(ℝ,ℝ)) (hd : ∀ r ∈ Ioo a b, HasDerivAt F (G r) r)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    F t-F s = ∫ r in s..t, G r := by
  have hle {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v) :
      (∫ r in u..v, G r) = F v-F u :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv F.continuous.continuousOn
      (fun r hr => hd r ⟨lt_of_le_of_lt hu.1 hr.1,lt_of_lt_of_le hr.2 hv.2⟩)
      (G.continuous.intervalIntegrable u v)
  rcases le_total s t with h | h
  · exact (hle hs ht h).symm
  · rw [intervalIntegral.integral_symm,hle ht hs h]; ring

/-- FTC on the actual closed cylinder, with no endpoint derivative assumption. -/
theorem closedCylinder_radial_integral_of_interior {S : ℝ} (hS : 0 ≤ S)
    (F G : C(AngularCylinder S,ℝ))
    (hd : ∀ (θ : AddCircle (2*Real.pi)) (r : ℝ) (hr : r ∈ Ioo (-S) S),
      HasDerivAt (fun x => F (projIcc (-S) S (by linarith) x,θ))
        (G (⟨r,hr.1.le,hr.2.le⟩,θ)) r)
    (θ : AddCircle (2*Real.pi)) (s t : Icc (-S) S) :
    F (t,θ)-F (s,θ) = ∫ r in s.val..t.val, G (projIcc (-S) S (by linarith) r,θ) := by
  let F' : C(ℝ,ℝ) := ⟨fun r => F (projIcc (-S) S (by linarith) r,θ),
    F.continuous.comp ((show Continuous (projIcc (-S) S (by linarith)) from continuous_projIcc).prodMk continuous_const)⟩
  let G' : C(ℝ,ℝ) := ⟨fun r => G (projIcc (-S) S (by linarith) r,θ),
    G.continuous.comp ((show Continuous (projIcc (-S) S (by linarith)) from continuous_projIcc).prodMk continuous_const)⟩
  have hh : ∀ r ∈ Ioo (-S) S, HasDerivAt F' (G' r) r := by
    intro r hr
    simpa only [F',G',ContinuousMap.coe_mk,projIcc_of_mem _ ⟨hr.1.le,hr.2.le⟩] using hd θ r hr
  have h := closedInterval_integral_of_interior_derivative (show -S ≤ S by linarith) F' G' hh s.property t.property
  simpa only [F',G',ContinuousMap.coe_mk,projIcc_of_mem _ s.property,projIcc_of_mem _ t.property] using h

end Steklov.Realization.Analytic.Neck
