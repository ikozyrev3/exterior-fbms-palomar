module

public import SteklovLean.Realization.Analytic.HolePhysicalPoissonSource

@[expose] public section

/-! The physical carrier is exactly the full closed Euclidean dyadic annulus. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_3ebbd22f_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem holePolarPoint_norm {s x : ℝ} (hs : 0≤s) (hx : 0≤x)
    (θ : AddCircle (2*Real.pi)) : ‖holePolarPoint s x θ‖=s*x := by
  obtain ⟨θ,rfl⟩ := QuotientAddGroup.mk_surjective θ
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hs hx)).mp
  rw [← Complex.normSq_eq_norm_sq]
  simp only [holePolarPoint,Complex.normSq_apply,circleFirstCosine_real,circleFirstSine_real]
  nlinarith only [congrArg (fun z : ℝ => (s*x)^2*z) (Real.cos_sq_add_sin_sq θ)]

theorem holePhysicalAnnulus_eq {s : ℝ} (hs : 0<s) :
    range (holePolarMap s)={z : ℂ | s≤‖z‖ ∧ ‖z‖≤2*s} := by
  ext z
  constructor
  · rintro ⟨p,rfl⟩
    change s≤‖holePolarPoint s p.1.val p.2‖ ∧ ‖holePolarPoint s p.1.val p.2‖≤2*s
    rw [holePolarPoint_norm hs.le (by linarith [p.1.property.1])]
    constructor <;> nlinarith [p.1.property.1,p.1.property.2]
  · intro hz
    have hx : ‖z‖/s∈Icc (1 : ℝ) 2 :=
      ⟨(one_le_div hs).mpr hz.1,(div_le_iff₀ hs).mpr hz.2⟩
    refine ⟨(⟨‖z‖/s,hx⟩,(z.arg : AddCircle (2*Real.pi))),?_⟩
    have he : s*(‖z‖/s)=‖z‖ := by field_simp
    change holePolarPoint s (‖z‖/s) (z.arg : AddCircle (2*Real.pi))=z
    apply Complex.ext
    · change s*(‖z‖/s)*circleCosine (2*Real.pi) 1 (z.arg : AddCircle (2*Real.pi))=z.re
      rw [he,circleFirstCosine_real]
      exact Complex.norm_mul_cos_arg z
    · change s*(‖z‖/s)*circleSine (2*Real.pi) 1 (z.arg : AddCircle (2*Real.pi))=z.im
      rw [he,circleFirstSine_real]
      exact Complex.norm_mul_sin_arg z

end Steklov.Realization.Analytic
