module

public import SteklovLean.Realization.Finite.HorizontalInversePatch
public import SteklovLean.Realization.Finite.ResidualInverseNorm
public import SteklovLean.Realization.Finite.ScaledGraphInverse

@[expose] public section

/-! Physical norm of the inverse on a covered target ball. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function
open scoped NNReal ContDiff
namespace SteklovLean.Realization.Finite

/-- Uniform inverse estimates on a target ball obtained from the source
ball by contraction. Both radii and the actual inverse are explicit. -/
theorem uniform_covered_inverse_norm
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    (k : ℕ) {a M : ℝ} {q : ℝ≥0} (ha : 0 < a) (ha1 : a < 1)
    (hM : 0 ≤ M) (hq : q < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {S : Set E} (hs : IsOpen S) {d : E → E} {R r : ℝ},
      0 < R → R ≤ r → Metric.closedBall 0 R ⊆ S →
      ScaledHolder.MemScaledHolder S (k+1) a r d →
      ScaledHolder.scaledHolderNorm S (k+1) a r d ≤ M*r →
      LipschitzOnWith q d S →
      (∀ x ∈ S, ContDiffAt ℝ (k+1) d x) →
      let U := Metric.ball (d 0) ((1-(q:ℝ))*R)
      let p := invFunOn (fun x => x+d x) S
      ScaledHolder.MemScaledHolder U k a r p ∧
        ScaledHolder.scaledHolderNorm U k a r p ≤
          (((k:ℝ)+1)+(2:ℝ)^(1-a))*(r*C) := by
  obtain ⟨C,hC,hbound⟩ := uniform_scaled_graph_inverse (E := E) k ha ha1
    hM (by norm_num : (0:ℝ) ≤ 1) q.coe_nonneg
    (by exact_mod_cast hq)
  refine ⟨C,hC,?_⟩
  intro S hs d R r hR hRr hsub hd hdN hl hdiff
  let f := fun x => x+d x
  let U := Metric.ball (d 0) ((1-(q:ℝ))*R)
  have hsubU : U ⊆ f '' Metric.closedBall 0 R := by
    simpa only [zero_add] using displacement_target_ball d 0 hR hq (hl.mono hsub)
  have hm : MapsTo (invFunOn f S) U S := fun y hy =>
    invFunOn_mem (image_mono hsub (hsubU hy))
  have he (y) (hy : y ∈ U) : f (invFunOn f S y) = y :=
    invFunOn_eq (image_mono hsub (hsubU hy))
  have hi : InjOn f S := by
    intro x hx y hy heq
    have hh := lower_dist_of_displacement d S q.coe_nonneg
      (fun x hx y hy => by simpa only [dist_eq_norm] using hl.dist_le_mul x hx y hy)
      x hx y hy
    change x+d x = y+d y at heq
    rw [heq, dist_self] at hh
    have : 0 < 1-(q:ℝ) := sub_pos.mpr (by exact_mod_cast hq)
    exact dist_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hh this) dist_nonneg)
  have hg : ∀ y ∈ U, ContDiffAt ℝ (k+1) (invFunOn f S) y := by
    have hh := displacement_inverse_patch_smooth d 0 hR hq (hl.mono hsub)
      hs hsub hi (by exact_mod_cast (show k+1 ≠ 0 by omega)) hdiff hq hl
    simpa only [zero_add] using hh
  have hz (y) (hy : y ∈ U) : ‖invFunOn f S y‖ ≤ 1*r := by
    obtain ⟨x,hx,hxy⟩ := hsubU hy
    have hh : invFunOn f S y = x := by rw [← hxy]; exact hi.leftInvOn_invFunOn (hsub hx)
    rw [hh, one_mul]
    exact (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx : ‖x‖ ≤ R) |>.trans hRr
  have hdiam : ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ 2*r := by
    intro x hx y hy
    have hx' := Metric.mem_ball.mp hx
    have hy' := Metric.mem_ball.mp hy
    have hq0 := q.coe_nonneg
    have ht := dist_triangle x (d 0) y
    rw [dist_comm (d 0) y] at ht
    nlinarith
  have hd1 (x) (hx : x ∈ S) : ‖fderiv ℝ d x‖ ≤ (q:ℝ) :=
    norm_fderiv_le_of_lipschitzOn ℝ (hs.mem_nhds hx) hl
  exact hbound hs Metric.isOpen_ball (convex_ball _ _) d (invFunOn f S)
    (hR.trans_le hRr) hd hdN hd1 hg hm he hz hdiam

end SteklovLean.Realization.Finite


