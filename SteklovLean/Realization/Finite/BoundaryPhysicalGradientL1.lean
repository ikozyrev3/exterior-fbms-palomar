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

/-- The genuine local inverse has a linear lower bound in physical radius.
This is derived from the smooth horizontal map and its exact right inverse. -/
theorem nativeBoundaryPhysicalInverse_radius_lower {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (θ : ℝ)
    (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ)
    (hg : ContDiffAt ℝ 2 (nativeBoundaryPhysicalInverse c θ g) 0)
    (hg0 : nativeBoundaryPhysicalInverse c θ g 0 = 0)
    (hinv : ∀ᶠ x : ℝ × ℝ in 𝓝 0,
      nativeBoundaryHorizontal c θ (nativeBoundaryPhysicalInverse c θ g x) = x) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ × ℝ in 𝓝 0,
      ‖x‖ ≤ K*‖nativeBoundaryPhysicalInverse c θ g x‖ := by
  let W := nativeBoundaryPhysicalInverse c θ g
  let N := nativeBoundaryHorizontal c θ
  let H := articleHorizontalProjection (articleAnnulusVerticalParam c θ)
  let shift : ℝ × ℝ → ℝ × ℝ := fun x => (Real.artanh c+x.1,θ+x.2)
  have hshift : ContDiff ℝ 1 shift := by dsimp [shift]; fun_prop
  have hshift0 : shift 0 = (Real.artanh c,θ) := by simp [shift]
  have hH : ContDiffAt ℝ 1 H (shift 0) := by
    rw [hshift0]
    exact ((articleAnnulusVerticalParam_contDiffAt hc hc1 θ).fst).of_le (by simp)
  have hN : ContDiffAt ℝ 1 N 0 := hH.comp 0 hshift.contDiffAt
  have hN0 : N 0 = 0 := by
    simp [N,nativeBoundaryHorizontal,articleHorizontalProjection,articleAnnulusVerticalParam,
      articleAnnulusVerticalCoordinates,articleActualAnnulusChart_center hc hc1]
  obtain ⟨K,S,hS,hK⟩ := hN.exists_lipschitzOnWith
  let B : ℝ := K+1
  have hB : 0 < B := by dsimp [B]; positivity
  have hWlim : Tendsto W (𝓝 0) (𝓝 0) := by simpa only [W,hg0] using hg.continuousAt.tendsto
  have h0 : (0:ℝ × ℝ) ∈ S := mem_of_mem_nhds hS
  refine ⟨B,hB,?_⟩
  filter_upwards [hWlim.eventually hS,hinv] with x hx hright
  change N (W x) = x at hright
  have hh := hK.dist_le_mul (W x) hx 0 h0
  have hh' : ‖x‖ ≤ (K:ℝ)*‖W x‖ := by
    simpa only [dist_eq_norm,sub_zero,hN0,hright] using hh
  exact hh'.trans (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (norm_nonneg _))


end SteklovLean.Realization.Finite


