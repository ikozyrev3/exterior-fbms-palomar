module

public import SteklovLean.Realization.Finite.BridgeFullAreaMoving
public import SteklovLean.Realization.Finite.ScaledHolderLocalToGlobal
public import SteklovLean.Realization.Finite.ShiftNormAlgebra

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- Transfer the patchwise estimates for the leading part P and
the remainder V to the literal vertical remainder on the round ring. -/
theorem tangentRing_area_transfer {α r A M K : ℝ} (ha : 0 < α) (ha1 : α < 1)
    (hr : 0 < r) (hr1 : r ≤ 1) (hA : 0 ≤ A) (hM : 0 ≤ M) (hK : 0 ≤ K)
    {B P V : ℝ × ℝ → ℝ}
    (hB : MemScaledHolder (Metric.ball 0 (3*r)) 4 α r (fun z => fullBaseDensity B z-1))
    (hBn : scaledHolderNorm (Metric.ball 0 (3*r)) 4 α r (fun z => fullBaseDensity B z-1) ≤ A*r^2)
    (hloc : ∀ x ∈ tangentRing r,
      let S := Metric.ball x (r/8)
      MemScaledHolder S 4 α r P ∧ scaledHolderNorm S 4 α r P ≤ M ∧
      MemScaledHolder S 4 α r V ∧ scaledHolderNorm S 4 α r V ≤ K*r^2) :
    let Q := fun x => fullBaseDensity B x*(P x+V x)-P x
    MemScaledHolder (tangentRing r) 4 α r Q ∧
    scaledHolderNorm (tangentRing r) 4 α r Q ≤
      2^5*13*(K+productConstant 4*A*(M+K))*r^2 := by
  intro Q
  let T := K+productConstant 4*A*(M+K)
  have ht : 0 ≤ T := by unfold T; positivity
  have hp : ∀ x ∈ tangentRing r,
      MemScaledHolder (Metric.ball x ((r/2)/4)) 4 α (r/2) Q ∧
      scaledHolderNorm (Metric.ball x ((r/2)/4)) 4 α (r/2) Q ≤ T*r^2 := by
    intro x hx
    rw [show r/2/4 = r/8 by ring]
    let S := Metric.ball x (r/8)
    have hu : UniqueDiffOn ℝ S := isOpen_ball.uniqueDiffOn
    have hc : Convex ℝ S := convex_ball _ _
    have hs : S ⊆ Metric.ball 0 (3*r) := by
      intro y hy
      have hn := (physicalRadiusFlatDisplacement_norm_bounds x).1.trans hx.2
      rw [mem_ball,dist_zero_right]
      have hh := dist_triangle y x 0
      rw [dist_zero_right,dist_zero_right] at hh
      linarith only [hn,hr,mem_ball.mp hy,hh]
    have hd (y) (hy : y ∈ S) (z) (hz : z ∈ S) : dist y z ≤ 2*r := by
      linarith only [dist_triangle_right y z x,mem_ball.mp hy,mem_ball.mp hz,hr]
    obtain ⟨hP,hPn,hV,hVn⟩ := hloc x hx
    have hw := memScaledHolder_subset hu isOpen_ball.uniqueDiffOn hs hB
    have hn := (scaledHolderNorm_subset_le hu isOpen_ball.uniqueDiffOn hs hB).trans hBn
    have hf := hP.add hV hu
    have hfn := (scaledHolderNorm_add_le hu hP hV).trans (add_le_add hPn
      (hVn.trans (mul_le_of_le_one_right hK (pow_le_one₀ hr.le hr1))))
    have hm := hw.mul hc hu (by positivity : 0 < 2*r) hd hf
    have hmn := (scaledHolderNorm_mul_le hc hu 4 hw hf hd).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hn (by positivity)) hfn
        (scaledHolderNorm_nonneg _ _ _ _ _) (by positivity))
    have he : Q = fun y => V y+(fullBaseDensity B y-1)*(P y+V y) := by
      funext y; unfold Q; ring
    rw [he]
    have hq := hV.add hm hu
    have hnq := (scaledHolderNorm_add_le hu hV hm).trans (add_le_add hVn hmn)
    have hh := scaledHolderNorm_radius_le hq (by positivity : 0 < r/2)
      (Λ := 1) le_rfl (by linarith only [hr] : r/2 ≤ 1*r)
    simp only [one_pow,one_mul] at hh
    exact ⟨hq.change_radius (by positivity),(hh.trans hnq).trans_eq (by unfold T; ring)⟩
  obtain ⟨hm,hn⟩ := scaledHolder_local_to_global (tangentRing_uniqueDiffOn hr) ha ha1
    (by positivity : 0 < r/2) (by positivity : 0 ≤ T*r^2) hp
  have hh := scaledHolderNorm_radius_le hm hr (Λ := 2) (by norm_num) (by linarith only : r ≤ 2*(r/2))
  refine ⟨hm.change_radius hr,(hh.trans (mul_le_mul_of_nonneg_left hn (by positivity))).trans_eq ?_⟩
  unfold T
  push_cast
  ring

end SteklovLean.Realization.Finite.BridgeScale
