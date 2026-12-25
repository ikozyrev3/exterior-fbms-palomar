module

public import SteklovLean.Realization.Analytic.Holder.CircleMoments
public import SteklovLean.Realization.Analytic.Holder.CircleParametricDerivative

@[expose] public section

/-! # Actual radial derivatives of real angular moments
The test's radial regularity passes under angular Haar integration; moment
profiles for real sine/cosine pairings are genuine C² functions.
-/

noncomputable section
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory
local instance localInstance_f5dcd107_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem continuous_mode (sine : Bool) (n : ℤ) :
    Continuous (realAngularMode (2 * Real.pi) sine n) := by
  cases sine
  · exact continuous_circleCosine _ _
  · exact continuous_circleSine _ _


theorem hasDerivAt_angularMoment_radial {F G : ℝ → AddCircle (2 * Real.pi) → ℝ}
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (hd : ∀ θ σ, HasDerivAt (fun t => F t θ) (G σ θ) σ) (sine : Bool) (n : ℤ) (σ : ℝ) :
    HasDerivAt (fun t => angularMoment (2 * Real.pi) (F t) sine n)
      (angularMoment (2 * Real.pi) (G σ) sine n) σ := by
  apply hasDerivAt_circleIntegral_of_continuous
    (F := fun t θ => realAngularMode (2 * Real.pi) sine n θ * F t θ)
    (G := fun t θ => realAngularMode (2 * Real.pi) sine n θ * G t θ)
  · exact ((continuous_mode sine n).comp continuous_snd).mul hF
  · exact ((continuous_mode sine n).comp continuous_snd).mul hG
  · intro θ t
    exact (hd θ t).const_mul _


end Steklov.Realization.Analytic.Holder
