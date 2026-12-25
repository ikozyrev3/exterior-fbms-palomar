module

public import SteklovLean.Realization.Finite.BoundaryGeneralChartNeumann

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

/-- Any two continuous local right inverses of the actual horizontal chart,
normalised at the marked point, agree near that point. -/
theorem nativeBoundaryPhysicalInverse_eventuallyEq {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (θ : ℝ)
    (g₁ g₂ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ)
    (h₁ : ContinuousAt (nativeBoundaryPhysicalInverse c θ g₁) 0)
    (h₂ : ContinuousAt (nativeBoundaryPhysicalInverse c θ g₂) 0)
    (h₁0 : nativeBoundaryPhysicalInverse c θ g₁ 0 = 0)
    (h₂0 : nativeBoundaryPhysicalInverse c θ g₂ 0 = 0)
    (hp₁ : ∀ᶠ x : ℝ × ℝ in 𝓝 0,
      nativeBoundaryHorizontal c θ (nativeBoundaryPhysicalInverse c θ g₁ x) = x)
    (hp₂ : ∀ᶠ x : ℝ × ℝ in 𝓝 0,
      nativeBoundaryHorizontal c θ (nativeBoundaryPhysicalInverse c θ g₂ x) = x) :
    nativeBoundaryPhysicalInverse c θ g₁ =ᶠ[𝓝 0] nativeBoundaryPhysicalInverse c θ g₂ := by
  let H := articleHorizontalProjection (articleAnnulusVerticalParam c θ)
  let q : ℝ × ℝ := (Real.artanh c,θ)
  have hCD : ContDiffAt ℝ ∞ H q := (articleAnnulusVerticalParam_contDiffAt hc hc1 θ).fst
  let L := (LinearEquiv.smulOfNeZero ℝ (ℝ × ℝ) c hc.ne').toContinuousLinearEquiv
  have hL : (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = c • ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    ext <;> simp [L,LinearEquiv.smulOfNeZero_apply]
  have hH : HasFDerivAt H (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) q := by
    rw [hL]
    exact articleAnnulusVerticalParam_horizontal_hasFDerivAt hc hc1 θ
  let e := hCD.toOpenPartialHomeomorph H hH (by simp)
  have he : (e : (ℝ × ℝ) → (ℝ × ℝ)) = H := rfl
  have hq : q ∈ e.source := hCD.mem_toOpenPartialHomeomorph_source hH (by simp)
  have he₁ := nativeBoundaryPhysicalInverse_eq_partialInverse g₁ h₁ h₁0 hp₁ e he hq
  have he₂ := nativeBoundaryPhysicalInverse_eq_partialInverse g₂ h₂ h₂0 hp₂ e he hq
  filter_upwards [he₁,he₂] with x hx₁ hx₂
  exact hx₁.trans hx₂.symm


end SteklovLean.Realization.Finite


