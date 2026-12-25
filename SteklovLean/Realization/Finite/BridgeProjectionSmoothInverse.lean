module

public import SteklovLean.Realization.Finite.BridgeProjectionBilipschitz
public import SteklovLean.Realization.Finite.BridgeProjectionScaledHolder
public import SteklovLean.Realization.Finite.GraphCoveredInverseNorm

@[expose] public section

noncomputable section
open Set Function
open scoped Topology ContDiff NNReal
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder

/-- A uniformly covered tangent disk carries the actual smooth inverse of the
normalized physical projection, with scaled Hölder bounds of arbitrary order. -/
theorem physicalRadius_projection_smooth_scaled_inverse (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ t r : ℝ, 0 < r → r ≤ δ →
      let S : Set (ℝ × ℝ) := Metric.ball 0 r
      let U : Set (ℝ × ℝ) := Metric.ball 0 (r/4)
      let P := physicalRadiusNormalizedCoordinates t
      let g := invFunOn P S
      (∀ y ∈ U, g y ∈ S ∧ P (g y) = y ∧ ContDiffAt ℝ ∞ g y) ∧
      MemScaledHolder U k α r g ∧ scaledHolderNorm U k α r g ≤ C*r := by
  obtain ⟨B,hB,hfirst⟩ := physicalRadiusNormalizedError_uniform_first_jet
  obtain ⟨_,_,hjets⟩ := physicalRadiusNormalizedError_uniform_jets 1
  obtain ⟨A,δ₀,hA,hδ₀,hscaled⟩ := physicalRadiusNormalizedError_scaled_holder (k+1) hα hα1
  obtain ⟨δ₁,hδ₁,hδ₁1,hbilip⟩ := physicalRadiusNormalizedCoordinates_uniform_bilipschitz
  obtain ⟨C,hC,hcovered⟩ := uniform_covered_inverse_norm (E := ℝ × ℝ) k hα hα1 hA.le (by norm_num : (1/2 : ℝ≥0) < 1)
  let δ := min δ₀ (min δ₁ (1/(2*(B+1))))
  let D := (((k:ℝ)+1)+(2:ℝ)^(1-α))*C
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₀le : δ ≤ δ₀ := min_le_left _ _
  have hδ₁le : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 := hδ₁le.trans hδ₁1
  have hδB : B*δ ≤ 1/2 := by
    have hh := (min_le_right δ₀ _).trans (min_le_right δ₁ (1/(2*(B+1))))
    have hp : 0 < 2*(B+1) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ B)
    have he : B*(1/(2*(B+1))) ≤ 1/2 := by
      rw [← mul_div_assoc,mul_one]
      apply (div_le_iff₀ hp).2
      nlinarith
    exact hmul.trans he
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D,δ,hD,hδ,?_⟩
  intro t r hr hrδ S U P g
  let e : ℝ × ℝ → ℝ × ℝ := fun x => physicalRadiusNormalizedCoordinates t x-x
  let T : Set (ℝ × ℝ) := Metric.closedBall 0 r
  have hT : Convex ℝ T := convex_closedBall _ _
  have hnorm (x : ℝ × ℝ) (hx : x ∈ T) : ‖x‖ ≤ r := by
    simpa [T,Metric.mem_closedBall,dist_zero_right] using hx
  have hr1 : r ≤ 1 := hrδ.trans hδ1
  have hediff (x : ℝ × ℝ) (hx : x ∈ T) : DifferentiableAt ℝ e x :=
    ((hjets t x ((hnorm x hx).trans hr1)).1).differentiableAt (by simp)
  have hebound (x : ℝ × ℝ) (hx : x ∈ T) : ‖fderiv ℝ e x‖ ≤ 1/2 :=
    (hfirst t x ((hnorm x hx).trans hr1)).trans
      ((mul_le_mul_of_nonneg_left ((hnorm x hx).trans hrδ) (by linarith)).trans hδB)
  have hLipT : LipschitzOnWith (1/2 : ℝ≥0) e T := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [dist_eq_norm,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using
      hT.norm_image_sub_le_of_norm_fderiv_le hediff hebound hy hx
  have hST : S ⊆ T := Metric.ball_subset_closedBall
  have hLip : LipschitzOnWith (1/2 : ℝ≥0) e S := hLipT.mono hST
  have hP : (fun x => x+e x) = P := by funext x; dsimp [e,P]; abel
  have he0 : e 0 = 0 := by
    change physicalRadiusNormalizedCoordinates t 0 - 0 = 0
    rw [sub_zero]
    change physicalRadiusNormalizedCoordinates t (0,0) = (0,0)
    exact physicalRadiusNormalizedCoordinates_zero t
  have hsub : Metric.closedBall (0 : ℝ × ℝ) (r/2) ⊆ S :=
    Metric.closedBall_subset_ball (by linarith)
  have hi : InjOn (fun x => x+e x) S := by
    rw [hP]
    apply (hbilip t).2.mono
    exact Subset.trans hST (Metric.closedBall_subset_closedBall (hrδ.trans hδ₁le))
  have hd (x : ℝ × ℝ) (hx : x ∈ S) : ContDiffAt ℝ ∞ e x :=
    (hjets t x (((hnorm x (hST hx)).trans hr1))).1
  have hm := hscaled t r hr (hrδ.trans hδ₀le)
  have hmb : scaledHolderNorm S (k+1) α r e ≤ A*r := by
    have hh := hm.2
    have hrr : r^2 ≤ r := by nlinarith
    exact hh.trans (mul_le_mul_of_nonneg_left hrr hA.le)
  have hsmooth := displacement_inverse_patch_smooth e 0 (show 0 < r/2 by positivity)
    (show (1/2 : ℝ≥0) < 1 by norm_num) (hLip.mono hsub) Metric.isOpen_ball hsub hi
    (show (∞ : WithTop ℕ∞) ≠ 0 by simp) hd (show (1/2 : ℝ≥0) < 1 by norm_num) hLip
  have hcover := displacement_target_ball e 0 (show 0 < r/2 by positivity)
    (show (1/2 : ℝ≥0) < 1 by norm_num) (hLip.mono hsub)
  have hest := hcovered Metric.isOpen_ball (d := e) (R := r/2) (r := r)
    (by positivity) (by linarith) hsub hm.1 hmb hLip
    (fun x hx => (hd x hx).of_le (by simp))
  have hU : Metric.ball ((0 : ℝ × ℝ)+e 0) ((1-((1/2 : ℝ≥0):ℝ))*(r/2)) = U := by
    simp [he0,U]; congr 1; ring
  rw [hU] at hcover hsmooth
  have hU' : Metric.ball (e 0) ((1-((1/2 : ℝ≥0):ℝ))*(r/2)) = U := by
    simpa only [zero_add] using hU
  rw [hU',hP] at hest
  constructor
  · intro y hy
    have hyim : y ∈ P '' S := image_mono hsub (by simpa only [hP] using hcover hy)
    refine ⟨invFunOn_mem hyim,invFunOn_eq hyim,?_⟩
    simpa only [hP] using hsmooth y hy
  · simpa [D,g,S,mul_assoc,mul_comm r C] using hest

end SteklovLean.Realization.Finite.BridgeScale


