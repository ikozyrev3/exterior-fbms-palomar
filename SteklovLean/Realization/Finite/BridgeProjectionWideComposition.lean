module

public import SteklovLean.Realization.Finite.BridgeProjectionInverseComposition
public import SteklovLean.Realization.Finite.BridgeProjectionWideCenter
public import SteklovLean.Realization.Finite.ScaledHolderLinearPost
public import SteklovLean.Realization.Finite.ScaledSmoothCoefficient

@[expose] public section

noncomputable section
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Uniform positive-order pullback through the actual nonlinear physical
projection, on moving annulus patches. -/
theorem physical_projection_wide_center_composition (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hk : 1 ≤ k) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ t r : ℝ, 0 < r → r ≤ δ →
      ∀ y₀ : ℝ × ℝ, r/2 ≤ ‖y₀‖ → ‖y₀‖ ≤ 2*r →
      let U : Set (ℝ × ℝ) := Metric.ball y₀ (r/8)
      let S : Set Plane := closedAnnulus (r/8) (80*(r/8))
      let g := invFunOn (physicalRadiusNormalizedCoordinates t) (Metric.ball 0 (16*r))
      let G := inversePoleCoordinatesCLM ∘ g
      MapsTo G U S ∧ ∀ v : Plane → ℝ, MemScaledHolder S k α (r/8) v →
        MemScaledHolder U k α (r/8) (v ∘ G) ∧
        scaledHolderNorm U k α (r/8) (v ∘ G) ≤ K*scaledHolderNorm S k α (r/8) v := by
  obtain ⟨δ,C,hδ,hC,hinv⟩ := physical_projection_inverse_wide_center_patch k hα hα1
  let M := 8*‖inversePoleCoordinatesCLM‖*C
  let K := compositionConstant α k M M
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (compositionConstant_ge_one α k hM hM)
  refine ⟨δ,K,hδ,hK,?_⟩
  intro t r hr hrδ y₀ hy₀l hy₀u U S g G
  have hin := hinv t r hr hrδ y₀ hy₀l hy₀u
  have hm : MapsTo G U S := by
    intro y hy
    have hh := hin.1 y hy
    have hb := inversePoleCoordinates_norm_bounds (g y)
    change r/8 ≤ ‖inversePoleCoordinatesCLM (g y)‖ ∧
      ‖inversePoleCoordinatesCLM (g y)‖ ≤ 80*(r/8)
    constructor <;> linarith [hh.2.2.2.1,hh.2.2.2.2,hb.1,hb.2]
  have hG := memScaledHolder_linear_post Metric.isOpen_ball.uniqueDiffOn inversePoleCoordinatesCLM hin.2.1
  have hGn := (scaledHolderNorm_linear_post_le Metric.isOpen_ball.uniqueDiffOn inversePoleCoordinatesCLM hin.2.1).trans
    (mul_le_mul_of_nonneg_left hin.2.2 (norm_nonneg _))
  have hG' := hG.change_radius (by positivity : 0 < r/8)
  have hGn' : scaledHolderNorm U k α (r/8) G ≤ ‖inversePoleCoordinatesCLM‖*(C*r) := by
    have hh := scaledHolderNorm_radius_le hG (by positivity : 0 < r/8) (Λ := 1) le_rfl (by linarith : r/8 ≤ 1*r)
    exact (by simpa using hh.trans (by simpa using hGn))
  have hratio : scaledHolderNorm U k α (r/8) G/(r/8) ≤ M := by
    apply (div_le_iff₀ (by positivity : 0 < r/8)).2
    dsimp [M]
    nlinarith [hGn']
  have hz : 0 ≤ scaledHolderNorm U k α (r/8) G/(r/8) :=
    div_nonneg (scaledHolderNorm_nonneg _ _ _ _ _) (by positivity)
  have hd : ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ 2*(r/8) := by
    intro x hx y hy
    have hx' : dist x y₀ < r/8 := hx
    have hy' : dist y y₀ < r/8 := hy
    have hh := dist_triangle x y₀ y
    rw [dist_comm y₀ y] at hh
    linarith
  have hu : UniqueDiffOn ℝ S := closedAnnulus_uniqueDiffOn (by positivity) (by linarith)
  refine ⟨hm,?_⟩
  intro v hv
  have hcomp := scaledHolderNorm_comp_positive_order_le (convex_ball y₀ (r/8))
    Metric.isOpen_ball.uniqueDiffOn hu hk hv hG' hm hd
  have hmono := (compositionConstant_mono_lipschitz hα.le k hz hz hratio).trans
    (compositionConstant_mono_size hα.le k hz hratio hM)
  refine ⟨memScaledHolder_comp_positive_order (convex_ball y₀ (r/8))
    Metric.isOpen_ball.uniqueDiffOn hu (by positivity : 0 < 2*(r/8)) hd hk hv hG' hm,?_⟩
  exact hcomp.trans (mul_le_mul_of_nonneg_right hmono (scaledHolderNorm_nonneg _ _ _ _ _))
end SteklovLean.Realization.Finite.BridgeScale


