module

public import SteklovLean.Realization.Finite.BridgeCylinderTangentChart
public import SteklovLean.Realization.Finite.PhysicalRadiusUniformLocal
public import SteklovLean.Realization.Finite.ScaledHolderOpenRestriction
public import SteklovLean.Realization.Finite.ScaledHolderRadiusComparison

@[expose] public section

noncomputable section
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder

/-- On every smaller radius-sized patch centered in a wider physical annulus, the actual
inverse projection has a uniform all-order scaled Hölder bound. -/
theorem physical_projection_inverse_wide_center_patch (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ t r : ℝ, 0 < r → r ≤ δ →
      ∀ y₀ : ℝ × ℝ, r/2 ≤ ‖y₀‖ → ‖y₀‖ ≤ 2*r →
        let S : Set (ℝ × ℝ) := Metric.ball 0 (16*r)
        let U : Set (ℝ × ℝ) := Metric.ball y₀ (r/8)
        let g := invFunOn (physicalRadiusNormalizedCoordinates t) S
        (∀ y ∈ U, g y ∈ S ∧ physicalRadiusNormalizedCoordinates t (g y) = y ∧
          ContDiffAt ℝ ∞ g y ∧ r/8 ≤ ‖g y‖ ∧ ‖g y‖ ≤ 5*r) ∧
        MemScaledHolder U k α r g ∧ scaledHolderNorm U k α r g ≤ C*r := by
  obtain ⟨C₀,δ₀,hC₀,hδ₀,hinv⟩ := physicalRadius_projection_smooth_scaled_inverse k hα hα1
  obtain ⟨δ₁,hδ₁,_,hcoord⟩ := exists_uniform_physicalRadiusNormalizedCoordinates_norm_bounds
  let δ := min δ₀ δ₁/32
  let C := 16*C₀
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨δ,C,hδ,hC,?_⟩
  intro t r hr hrδ y₀ hy₀l hy₀u S U g
  have hR₀ : 16*r ≤ δ₀ := by
    have hh := hrδ.trans (show δ ≤ δ₀/32 from div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    linarith
  have hR₁ : 16*r < δ₁ := by
    have hh := hrδ.trans (show δ ≤ δ₁/32 from div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
    linarith
  let V : Set (ℝ × ℝ) := Metric.ball 0 ((16*r)/4)
  have hsub : U ⊆ V := by
    intro y hy
    have hy' : ‖y-y₀‖ < r/8 := by simpa [U,Metric.mem_ball,dist_eq_norm] using hy
    have hn := norm_add_le (y-y₀) y₀
    have he : y-y₀+y₀ = y := by abel
    rw [he] at hn
    have hybound : ‖y‖ < (16*r)/4 := by linarith
    simpa [V,Metric.mem_ball,dist_zero_right] using hybound
  have hh := hinv t (16*r) (by positivity) hR₀
  have hmem : MemScaledHolder U k α (16*r) g :=
    memScaledHolder_subset Metric.isOpen_ball.uniqueDiffOn Metric.isOpen_ball.uniqueDiffOn hsub hh.2.1
  have hnorm : scaledHolderNorm U k α (16*r) g ≤ C₀*(16*r) :=
    (scaledHolderNorm_subset_le Metric.isOpen_ball.uniqueDiffOn Metric.isOpen_ball.uniqueDiffOn hsub hh.2.1).trans hh.2.2
  have hmem' : MemScaledHolder U k α r g := hmem.change_radius hr
  have hnorm' : scaledHolderNorm U k α r g ≤ C*r := by
    have h := scaledHolderNorm_radius_le hmem hr (Λ := 1) le_rfl (by linarith : r ≤ 1*(16*r))
    calc
      _ ≤ 1^(k+1)*scaledHolderNorm U k α (16*r) g := h
      _ ≤ C₀*(16*r) := by simpa using hnorm
      _ = C*r := by dsimp [C]; ring
  refine ⟨?_,hmem',hnorm'⟩
  intro y hy
  have hg := hh.1 y (hsub hy)
  have hgsmall : ‖g y‖ < δ₁ := by
    have hgr : ‖g y‖ < 16*r := by simpa [S,Metric.mem_ball,dist_zero_right] using hg.1
    exact hgr.trans hR₁
  have hydev : ‖y-y₀‖ < r/8 := by simpa [U,Metric.mem_ball,dist_eq_norm] using hy
  have hytop : ‖y‖ < 9*r/4 := by
    have hn := norm_add_le (y-y₀) y₀
    have he : y-y₀+y₀ = y := by abel
    rw [he] at hn
    linarith
  have hylow : 3*r/8 < ‖y‖ := by
    have hn := norm_sub_norm_le y₀ y
    have he : ‖y₀-y‖ = ‖y-y₀‖ := norm_sub_rev _ _
    rw [he] at hn
    linarith
  have hcomp := hcoord t (g y) hgsmall
  rw [hg.2.1] at hcomp
  exact ⟨hg.1,hg.2.1,hg.2.2,by linarith [hcomp.2],by linarith [hcomp.1]⟩

/-- The controlled inverse patches are actual vertical projection charts:
each point corresponds to one distinct point of the original cylinder,
with the exact dimensionful projected coordinates and physical radius. -/
theorem physical_projection_inverse_wide_center_cylinder (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ c : ℝ, 0 < c → c < 1 →
      ∀ p : FraserSargentProperEmbedding.HalfCylinder (Real.artanh c), ∀ r : ℝ,
      0 < r → r ≤ δ → 16*r < (p.1 : ℝ)-Real.artanh c →
      ∀ y₀ : ℝ × ℝ, r/2 ≤ ‖y₀‖ → ‖y₀‖ ≤ 2*r →
        let S : Set (ℝ × ℝ) := Metric.ball 0 (16*r)
        let U : Set (ℝ × ℝ) := Metric.ball y₀ (r/8)
        let g := invFunOn (physicalRadiusNormalizedCoordinates p.1) S
        (∀ y ∈ U, ∃! q : FraserSargentProperEmbedding.HalfCylinder (Real.artanh c),
          q ≠ p ∧ cylinderPoleCoordinates p q = g y ∧
          physicalProjectedCoordinates p q = annulusRadius c p.1 • y ∧
          projectedRadius p q = annulusRadius c p.1*physicalRadiusFlatDisplacement y) ∧
        MemScaledHolder U k α r g ∧ scaledHolderNorm U k α r g ≤ C*r := by
  obtain ⟨δ₀,C,hδ₀,hC,hinv⟩ := physical_projection_inverse_wide_center_patch k hα hα1
  obtain ⟨δ₁,hδ₁,hchart⟩ := cylinder_tangent_chart_unique
  let δ := min δ₀ (δ₁/16)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ,C,hδ,hC,?_⟩
  intro c hc hc1 p r hr hrδ hmargin y₀ hy₀l hy₀u S U g
  have hr₀ : r ≤ δ₀ := hrδ.trans (min_le_left _ _)
  have hr₁ : 16*r ≤ δ₁ := by
    have hh := hrδ.trans (min_le_right δ₀ (δ₁/16))
    linarith
  have hin := hinv p.1 r hr hr₀ y₀ hy₀l hy₀u
  have hsub : U ⊆ Metric.ball (0 : ℝ × ℝ) ((16*r)/4) := by
    intro y hy
    have hy' : ‖y-y₀‖ < r/8 := by simpa [U,Metric.mem_ball,dist_eq_norm] using hy
    have hn := norm_add_le (y-y₀) y₀
    have he : y-y₀+y₀ = y := by abel
    rw [he] at hn
    have hnorm : ‖y‖ < (16*r)/4 := by linarith
    simpa [Metric.mem_ball,dist_zero_right] using hnorm
  refine ⟨?_,hin.2.1,hin.2.2⟩
  intro y hy
  have hg := hin.1 y hy
  have hgy : ‖g y‖ < 16*r := by simpa [S,Metric.mem_ball,dist_zero_right] using hg.1
  have hg0 : g y ≠ 0 := by
    intro he
    have hlow : r/8 ≤ ‖g y‖ := hg.2.2.2.1
    rw [he,norm_zero] at hlow
    linarith
  obtain ⟨q,hq,hunique⟩ := hchart c hc hc1 p (16*r) (by positivity) hr₁ hmargin y (hsub hy)
  have hne : q ≠ p := by
    intro he
    have hh := hq.2.1
    rw [he,cylinderPoleCoordinates_self] at hh
    exact hg0 hh.symm
  refine ⟨q,⟨hne,hq.2.1,hq.2.2.1,hq.2.2.2⟩,?_⟩
  intro q' hq'
  apply hunique q'
  exact ⟨by rw [hq'.2.1]; exact hgy,hq'.2.1,hq'.2.2.1,hq'.2.2.2⟩

end SteklovLean.Realization.Finite.BridgeScale


