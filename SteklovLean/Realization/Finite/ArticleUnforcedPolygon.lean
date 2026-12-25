module

public import SteklovLean.Realization.Finite.ArticleHalfFamily

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The zero-force polygon does not depend on a choice of force cutoff. -/
noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder ForceBallField CompactComplementEnds
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
private abbrev Plane := ℝ × ℝ

theorem exists_force_cutoff :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, χ (-x) = χ x) ∧ tsupport χ ⊆ Ioo (-1) 1 ∧
      (∀ x, 0 ≤ χ x) ∧ 0 < forceMass χ := by
  let f : ContDiffBump (0:ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  have hs : tsupport (f : ℝ → ℝ) ⊆ Ioo (-1) 1 := by
    rw [f.tsupport_eq]
    intro x hx
    have h : |x| ≤ 1/2 := by simpa [mem_closedBall,Real.dist_eq,f] using hx
    exact ⟨by linarith [abs_le.mp h],by linarith [abs_le.mp h]⟩
  exact ⟨f,f.contDiff,f.neg,hs,f.nonneg',force_mass_pos f.continuous f.nonneg' hs
    ⟨0,by rw [f.one_of_mem_closedBall (mem_closedBall_self f.rIn_pos.le)]; norm_num⟩⟩

theorem unforced_rectangle (χ ψ : ℝ → ℝ) (a k ρ : ℝ) (B : ℝ → ℝ → ℝ)
    (gap : Plane → ℝ) (outer : ℝ → Plane → ℝ) :
    extendedRectangle χ a k 0 ρ B gap outer = extendedRectangle ψ a k 0 ρ B gap outer := by
  have hf (s φ : ℝ) : forcedFactor χ a k 0 s φ = forcedFactor ψ a k 0 s φ := by
    simp [forcedFactor,forceHeight,forceAngle]
  have ht (sign r φ : ℝ) : tailParam χ a k 0 sign r φ = tailParam ψ a k 0 sign r φ := by
    unfold tailParam
    rw [show forcedFactor χ a k 0 = forcedFactor ψ a k 0 from funext fun s => funext (hf s)]
  have hh (s φ : ℝ) : forcedHalf χ a k 0 B s φ = forcedHalf ψ a k 0 B s φ := by
    simp [forcedHalf,forceVector,forceHeight,forceAngle]
  have he (sign : ℝ) : tailHeight χ a k 0 sign B = tailHeight ψ a k 0 sign B := by
    funext x
    simp only [tailHeight,ht,hh]
  have hr : rectangleMap χ a k 0 ρ B = rectangleMap ψ a k 0 ρ B := by
    funext x
    simp only [rectangleMap,longitudinal,cut,ht,hh]
  simp only [extendedRectangle,interpolant,he,hr]


end SteklovLean.Realization.Finite.BridgeScale
