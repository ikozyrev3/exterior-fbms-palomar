module

public import SteklovLean.Realization.Analytic.Holder.CircleMoments
public import SteklovLean.Realization.Analytic.Holder.CircleParametricDerivative

@[expose] public section

/-! # Actual radial derivatives of real angular moments
Joint continuity and genuine radial derivatives justify differentiating the
normalized angular Haar integral. No modal ODE is an assumption here.
-/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory
local instance localInstance_e0ede6c4_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def cylinderCircleSlice (F : C(ℝ × AddCircle (2 * Real.pi), ℝ)) (t : ℝ) : C(AddCircle (2 * Real.pi), ℝ) :=
  ⟨fun θ => F (t, θ), F.continuous.comp (continuous_const.prodMk continuous_id)⟩

def radialAngularMoment (F : C(ℝ × AddCircle (2 * Real.pi), ℝ)) (sine : Bool) (n : ℤ) (t : ℝ) : ℝ :=
  angularMoment (2 * Real.pi) (cylinderCircleSlice F t) sine n


theorem hasDerivAt_radialAngularMoment (F G : C(ℝ × AddCircle (2 * Real.pi), ℝ))
    (hd : ∀ (θ : AddCircle (2 * Real.pi)) (t : ℝ), HasDerivAt (fun x => F (x, θ)) (G (t, θ)) t)
    (sine : Bool) (n : ℤ) (t : ℝ) :
    HasDerivAt (radialAngularMoment F sine n) (radialAngularMoment G sine n t) t := by
  have hc : Continuous (realAngularMode (2 * Real.pi) sine n) := by
    cases sine
    · exact continuous_circleCosine _ _
    · exact continuous_circleSine _ _
  exact hasDerivAt_circleIntegral_of_continuous
    (F := fun x θ => realAngularMode (2 * Real.pi) sine n θ * F (x, θ))
    (G := fun x θ => realAngularMode (2 * Real.pi) sine n θ * G (x, θ))
    ((hc.comp continuous_snd).mul F.continuous) ((hc.comp continuous_snd).mul G.continuous)
    (fun θ x => (hd θ x).const_mul _) t


end Steklov.Realization.Analytic.Holder
