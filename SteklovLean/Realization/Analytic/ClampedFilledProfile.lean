module

public import SteklovLean.Realization.Analytic.FilledCylinderProfileHolder

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic.Neck
end Steklov.Realization.Analytic.Neck

@[expose] public section

/-! Bounded Lipschitz extension of genuine half-line profiles by endpoint
clamping. It is used for coefficient Holder norms, not for differentiating the extension. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Neck Set
local instance localInstance_fd6fa884_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def clampedFilledProfile (a : ℝ) (F : C(ℝ,ℝ)) : C(ℝ,ℝ) :=
  ⟨fun x => F (max a x),F.continuous.comp (continuous_const.max continuous_id)⟩

theorem clampedFilledProfile_eq {a x : ℝ} (F : C(ℝ,ℝ)) (hx : a≤x) :
    clampedFilledProfile a F x=F x := by simp [clampedFilledProfile,max_eq_right hx]

theorem abs_clampedFilledProfile_le {a M : ℝ} (F : C(ℝ,ℝ))
    (hM : ∀ t, a≤t → |F t|≤M) (x : ℝ) : |clampedFilledProfile a F x|≤M :=
  hM (max a x) (le_max_left _ _)

theorem clampedFilledProfile_lipschitz {a L : ℝ} (F : C(ℝ,ℝ))
    (hF : ∀ t, HasDerivAt F (deriv F t) t) (hL0 : 0≤L)
    (hL : ∀ t, a≤t → |deriv F t|≤L) (x y : ℝ) :
    |clampedFilledProfile a F x-clampedFilledProfile a F y|≤L*|x-y| := by
  have h := filledCylinderProfile_lipschitz F hF hL0 hL
    ((⟨max a x,(show max a x∈Ici a from le_max_left a x)⟩,0) : FilledCylinder a)
    ((⟨max a y,(show max a y∈Ici a from le_max_left a y)⟩,0) : FilledCylinder a)
  have hm : |max a x-max a y|≤|x-y| := by
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul,id_eq] using
      ((LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)).const_max a).dist_le_mul x y
  exact (show |clampedFilledProfile a F x-clampedFilledProfile a F y|≤L*|max a x-max a y| by
    simpa [clampedFilledProfile,Prod.dist_eq,Subtype.dist_eq,Real.dist_eq] using h).trans
    (mul_le_mul_of_nonneg_left hm hL0)

end Steklov.Realization.Analytic
