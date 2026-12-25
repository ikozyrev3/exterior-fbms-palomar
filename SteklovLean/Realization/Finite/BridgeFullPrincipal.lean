module

public import SteklovLean.Realization.Finite.ArticleCatenoidTail
public import SteklovLean.Realization.Finite.BoundaryVerticalNativeLog
public import SteklovLean.Realization.Finite.BridgeFullAreaMoving
public import SteklovLean.Realization.Finite.ScaledHolderSmoothBall

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

/-- The two linear coefficients are the components in the orthonormal
tangent frame, with the conformal scale already divided out. -/
def fullGapPrincipal (a u v : ℝ) (x : ℝ × ℝ) : ℝ :=
  articleCatenoidLogTail a (physicalRadiusFlatDisplacement x) + (u*x.1+v*x.2)

theorem tangentRing_log_patch {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ 1/8 → ∀ x ∈ tangentRing r,
      let S := Metric.ball x (r/8)
      let f := fun y => Real.log (physicalRadiusFlatDisplacement y)
      MemScaledHolder S 4 α r f ∧ scaledHolderNorm S 4 α r f ≤ C*(1+|Real.log r|) := by
  obtain ⟨A,hA,hjets⟩ := nativeFlatLog_annular_jets 5
  refine ⟨((4:ℝ)+1+2^(1-α))*(4^5*A),by positivity,?_⟩
  intro r hr hr1 x hx S f
  have hnear (y : ℝ × ℝ) (hy : y ∈ S) : r ≤ 4*‖y‖ ∧ 2*‖y‖ ≤ 1 := by
    have h := physicalRadiusFlatDisplacement_norm_bounds x
    have h1 := dist_triangle y x 0
    have h2 := dist_triangle x y 0
    rw [dist_zero_right,dist_zero_right] at h1
    rw [dist_zero_right,dist_zero_right,dist_comm x y] at h2
    constructor <;> linarith [mem_ball.mp hy,hx.1,hx.2,h.1,h.2]
  have hf (y) (hy : y ∈ S) := hjets y r hr (hnear y hy).1 (hnear y hy).2
  have hd (y) (hy : y ∈ S) (z) (hz : z ∈ S) : dist y z ≤ 2*r := by
    linarith [dist_triangle_right y z x,mem_ball.mp hy,mem_ball.mp hz]
  have hc : ContDiffOn ℝ 5 f S := fun y hy => (hf y hy).1.contDiffWithinAt
  have hj : ∀ j ≤ 4+1, ∀ y ∈ S, r^j*‖iteratedFDerivWithin ℝ j f S y‖ ≤
      4^5*A*(1+|Real.log r|) := by
    intro j hj y hy
    rw [iteratedFDerivWithin_of_isOpen j isOpen_ball hy]
    have hp : r^j ≤ 4^5*‖y‖^j := by
      apply (pow_le_pow_left₀ hr.le (hnear y hy).1 j).trans
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
    apply (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans
    rw [mul_assoc,mul_assoc (4^5:ℝ) A]
    exact mul_le_mul_of_nonneg_left ((hf y hy).2 j hj) (by positivity)
  obtain ⟨hm,hn⟩ := scaled_holder_from_jets_uniform (k := 4) (convex_ball _ _) isOpen_ball
    ha ha1 hr (by positivity : 0 ≤ 4^5*A*(1+|Real.log r|)) hd hc hj
  exact ⟨hm,hn.trans_eq (by push_cast; ring)⟩

theorem smooth_patch (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f) {α : ℝ}
    (ha : 0 < α) (ha1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ 1/8 → ∀ x ∈ tangentRing r,
      let S := Metric.ball x (r/8)
      MemScaledHolder S 4 α r f ∧ scaledHolderNorm S 4 α r f ≤ C := by
  let U := Metric.ball (0:ℝ × ℝ) 1
  have hu : MemScaledHolder U 4 α 1 f :=
    memScaledHolder_smooth_ball f hf 0 1 4 zero_lt_one ha ha1 zero_lt_one
  refine ⟨scaledHolderNorm U 4 α 1 f+1,
    add_pos_of_nonneg_of_pos (scaledHolderNorm_nonneg _ _ _ _ _) zero_lt_one,?_⟩
  intro r hr hr1 x hx S
  have hs : S ⊆ U := by
    intro y hy
    have hn := (physicalRadiusFlatDisplacement_norm_bounds x).1.trans hx.2
    rw [mem_ball,dist_zero_right]
    have hh := dist_triangle y x 0
    rw [dist_zero_right,dist_zero_right] at hh
    linarith [mem_ball.mp hy]
  have hm := memScaledHolder_subset isOpen_ball.uniqueDiffOn isOpen_ball.uniqueDiffOn hs hu
  have hn := scaledHolderNorm_radius_le hm hr (Λ := 1) le_rfl (by linarith : r ≤ 1*1)
  simp only [one_pow,one_mul] at hn
  exact ⟨hm.change_radius hr,hn.trans ((scaledHolderNorm_subset_le isOpen_ball.uniqueDiffOn
    isOpen_ball.uniqueDiffOn hs hu).trans (le_add_of_nonneg_right zero_le_one))⟩


/-- Uniform patch bound in terms of a common budget for the two logs. -/
theorem fullGapPrincipal_patch {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a u v r X : ℝ), 0 < a → |u| ≤ a → |v| ≤ a →
      0 < r → r ≤ 1/8 → 1+|Real.log r| ≤ X → |Real.log (2/a)| ≤ X →
      ∀ x ∈ tangentRing r, let S := Metric.ball x (r/8)
      MemScaledHolder S 4 α r (fullGapPrincipal a u v) ∧
      scaledHolderNorm S 4 α r (fullGapPrincipal a u v) ≤ C*a*X := by
  obtain ⟨A,hA,hf⟩ := tangentRing_log_patch ha ha1
  obtain ⟨B,hB,hg⟩ := smooth_patch (fun _ => 1) contDiff_const ha ha1
  obtain ⟨C,hC,hh⟩ := smooth_patch Prod.fst contDiff_fst ha ha1
  obtain ⟨D,hD,hi⟩ := smooth_patch Prod.snd contDiff_snd ha ha1
  refine ⟨A+B+C+D,by positivity,?_⟩
  intro a u v r X ha' hu hv hr hr1 hx hb x hx' S
  have hs : UniqueDiffOn ℝ S := isOpen_ball.uniqueDiffOn
  obtain ⟨hf,hfn⟩ := hf r hr hr1 x hx'
  obtain ⟨hg,hgn⟩ := hg r hr hr1 x hx'
  obtain ⟨hh,hhn⟩ := hh r hr hr1 x hx'
  obtain ⟨hi,hin⟩ := hi r hr hr1 x hx'
  let b := Real.log (2/a)
  let F := a • (fun y => Real.log (physicalRadiusFlatDisplacement y))
  let G := (a*b) • (fun _ : ℝ × ℝ => (1:ℝ))
  let H := u • (Prod.fst : ℝ × ℝ → ℝ)
  let I := v • (Prod.snd : ℝ × ℝ → ℝ)
  have he : EqOn (F+G+(H+I)) (fullGapPrincipal a u v) S := by
    intro y hy
    have hxy := dist_triangle x y 0
    rw [dist_zero_right,dist_zero_right,dist_comm x y] at hxy
    have hn : 0 < physicalRadiusFlatDisplacement y := by
      linarith only [hr,hxy,mem_ball.mp hy,hx'.1,(physicalRadiusFlatDisplacement_norm_bounds x).2,
        (physicalRadiusFlatDisplacement_norm_bounds y).1]
    simp only [F,G,H,I,Pi.add_apply,Pi.smul_apply,smul_eq_mul,b,fullGapPrincipal,
      articleCatenoidLogTail,Real.log_mul (by positivity : 2/a ≠ 0) hn.ne']
    ring
  have hF := hf.const_smul hs a
  have hG := hg.const_smul hs (a*b)
  have hH := hh.const_smul hs u
  have hI := hi.const_smul hs v
  have hFG := hF.add hG hs
  have hHI := hH.add hI hs
  refine ⟨(hFG.add hHI hs).congr he,?_⟩
  have heq : scaledHolderNorm S 4 α r (F+G+(H+I)) =
      scaledHolderNorm S 4 α r (fullGapPrincipal a u v) :=
    congrArg ENNReal.toReal (eScaledHolderNorm_congr S 4 α r he)
  rw [← heq]
  apply (scaledHolderNorm_add_le hs hFG hHI).trans
  apply (add_le_add (scaledHolderNorm_add_le hs hF hG) (scaledHolderNorm_add_le hs hH hI)).trans
  rw [scaledHolderNorm_smul _ hs hf,scaledHolderNorm_smul _ hs hg,
    scaledHolderNorm_smul _ hs hh,scaledHolderNorm_smul _ hs hi]
  simp only [Real.norm_eq_abs,abs_mul,abs_of_pos ha']
  have hX : 1 ≤ X := by linarith [abs_nonneg (Real.log r)]
  have hax := le_mul_of_one_le_right ha'.le hX
  have h1 := mul_le_mul_of_nonneg_left (hfn.trans (mul_le_mul_of_nonneg_left hx hA.le)) ha'.le
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hb ha'.le) hgn
    (scaledHolderNorm_nonneg _ _ _ _ _) (ha'.le.trans hax)
  have h3 := mul_le_mul (hu.trans hax) hhn (scaledHolderNorm_nonneg _ _ _ _ _) (ha'.le.trans hax)
  have h4 := mul_le_mul (hv.trans hax) hin (scaledHolderNorm_nonneg _ _ _ _ _) (ha'.le.trans hax)
  exact (add_le_add (add_le_add h1 h2) (add_le_add h3 h4)).trans_eq (by ring)

end SteklovLean.Realization.Finite.BridgeScale
