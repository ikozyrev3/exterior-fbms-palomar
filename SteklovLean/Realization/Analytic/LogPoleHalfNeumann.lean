module

public import SteklovLean.Realization.Analytic.LogPoleCartesianSeed

@[expose] public section

/-! Only the actual flat logarithmic seed is reflected at a half centre.
Its true normal derivative vanishes on the straight boundary away from
the pole, including the two future cut corners. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_e6bfdcf1_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem logPoleComplexSeed_radial (z : ℂ) (hz : z≠0) :
    logPoleComplexSeed z=logPoleRadialSeed ‖z‖ := by
  have hr : 0<‖z‖ := norm_pos_iff.mpr hz
  have he : realPolarPoint ‖z‖ z.arg=Complex.equivRealProdCLM z :=
    Prod.ext (Complex.norm_mul_cos_arg z) (Complex.norm_mul_sin_arg z)
  unfold logPoleComplexSeed
  rw [← he,logPoleCartesianSeed_polar hr]

theorem logPoleComplexSeed_half_reflection (z : ℂ) :
    logPoleComplexSeed (-(star z))=logPoleComplexSeed z := by
  by_cases hz : z=0
  · simp only [hz,star_zero,neg_zero]
  · have hs : -(star z)≠0 := by simpa using hz
    rw [logPoleComplexSeed_radial _ hs,logPoleComplexSeed_radial z hz,norm_neg,norm_star]

theorem logPoleCartesianSeed_half_reflection (x y : ℝ) :
    logPoleCartesianSeed (-x,y)=logPoleCartesianSeed (x,y) := by
  have he : -(star (⟨x,y⟩ : ℂ))=(⟨-x,y⟩ : ℂ) := by apply Complex.ext <;> simp
  have h := logPoleComplexSeed_half_reflection (⟨x,y⟩ : ℂ)
  rw [he] at h
  exact h

theorem real_even_deriv_zero (f : ℝ→ℝ) (hf : ∀ x, f (-x)=f x) : deriv f 0=0 := by
  have he : (fun x ↦ f (-x))=f := funext hf
  have h := deriv_comp_neg (f := f) (x := (0 : ℝ))
  have hd : deriv f 0=-(deriv f 0) :=
    (congrArg (fun F : ℝ→ℝ ↦ deriv F 0) he).symm.trans (by simpa only [neg_zero] using h)
  linarith

theorem logPoleCartesianSeed_half_normal_zero (y : ℝ) :
    deriv (fun x ↦ logPoleCartesianSeed (x,y)) 0=0 :=
  real_even_deriv_zero _ (fun x ↦ logPoleCartesianSeed_half_reflection x y)

theorem logPoleCartesianSeed_half_hasDerivAt (y : ℝ) (hy : y≠0) :
    HasDerivAt (fun x ↦ logPoleCartesianSeed (x,y)) 0 0 := by
  have hz : (⟨0,y⟩ : ℂ)≠0 := fun h ↦ hy (congrArg Complex.im h)
  have hc : ContDiff ℝ 2 (fun x : ℝ ↦ (⟨x,y⟩ : ℂ)) := by
    change ContDiff ℝ 2 (fun x : ℝ ↦ Complex.equivRealProdCLM.symm (x,y))
    fun_prop
  have h := ContDiffAt.comp (f := fun x : ℝ ↦ (⟨x,y⟩ : ℂ)) (g := logPoleComplexSeed)
    0 (contDiffAt_logPoleComplexSeed _ hz) hc.contDiffAt
  have hd : DifferentiableAt ℝ (fun x ↦ logPoleCartesianSeed (x,y)) 0 := h.differentiableAt (by norm_num)
  exact hd.hasDerivAt.congr_deriv (logPoleCartesianSeed_half_normal_zero y)

end Steklov.Realization.Analytic
