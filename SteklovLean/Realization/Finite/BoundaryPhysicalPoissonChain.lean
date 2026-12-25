module

public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Finite.BoundaryPhysicalInverseGap

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000


/-- The actual local inverse of the horizontal projection has the inverse
scalar differential at the marked boundary centre. -/
theorem nativeBoundaryPhysicalInverse_hasFDerivAt_center {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (θ : ℝ)
    (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ)
    (hg : ContDiffAt ℝ 2 (nativeBoundaryPhysicalInverse c θ g) 0)
    (hg0 : nativeBoundaryPhysicalInverse c θ g 0 = 0)
    (hinv : ∀ᶠ x : ℝ × ℝ in 𝓝 0,
      nativeBoundaryHorizontal c θ (nativeBoundaryPhysicalInverse c θ g x) = x) :
    HasFDerivAt (nativeBoundaryPhysicalInverse c θ g)
      (c⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0 := by
  let W := nativeBoundaryPhysicalInverse c θ g
  let q : ℝ × ℝ := (Real.artanh c,θ)
  let H := articleHorizontalProjection (articleAnnulusVerticalParam c θ)
  have hT : HasFDerivAt (fun w : ℝ × ℝ => q+w) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0 := by
    simpa using (hasFDerivAt_id (0:ℝ × ℝ)).const_add q
  have hH : HasFDerivAt H (c • ContinuousLinearMap.id ℝ (ℝ × ℝ)) (q+0) := by
    simpa [H,q] using articleAnnulusVerticalParam_horizontal_hasFDerivAt hc hc1 θ
  have hN : HasFDerivAt (nativeBoundaryHorizontal c θ)
      (c • ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0 := by
    have hh := hH.comp 0 hT
    change HasFDerivAt (fun w => H (q+w)) _ 0 at hh
    have he : (fun w => H (q+w)) = nativeBoundaryHorizontal c θ := by
      funext w
      cases w
      rfl
    rw [he] at hh
    simpa only [ContinuousLinearMap.comp_id] using hh
  have hW : HasFDerivAt W (fderiv ℝ W 0) 0 := (hg.differentiableAt (by norm_num)).hasFDerivAt
  have hN' : HasFDerivAt (nativeBoundaryHorizontal c θ)
      (c • ContinuousLinearMap.id ℝ (ℝ × ℝ)) (W 0) := by simpa [W,hg0] using hN
  have hinv' : (nativeBoundaryHorizontal c θ ∘ W) =ᶠ[𝓝 0] id := hinv
  have hcomp := (hN'.comp 0 hW).congr_of_eventuallyEq hinv'.symm
  have hL : (c • ContinuousLinearMap.id ℝ (ℝ × ℝ)).comp (fderiv ℝ W 0) =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) := hcomp.fderiv.symm.trans (hasFDerivAt_id _).fderiv
  have hD : fderiv ℝ W 0 = c⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    apply ContinuousLinearMap.ext
    intro x
    have hh := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => L x) hL
    simp only [ContinuousLinearMap.comp_apply,smul_apply,ContinuousLinearMap.id_apply] at hh ⊢
    have hh' := congrArg (fun y : ℝ × ℝ => c⁻¹ • y) hh
    simpa [smul_smul,hc.ne'] using hh'
  rw [← hD]
  exact hW


end SteklovLean.Realization.Finite


