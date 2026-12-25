module

public import SteklovLean.Realization.Finite.BoundaryVerticalLogCoefficient
public import SteklovLean.Realization.Finite.BoundaryVerticalNativeLog
public import SteklovLean.Realization.Finite.ComplexHalfAnnulusProduct

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder BridgeScale
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- The exact logarithmic error due to the vertical and radial coefficients.
No logarithmic loss is incurred by the coefficients themselves. -/
theorem criticalBranch_verticalPoleLogProduct_holder
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ t K : ℝ, 0 < t ∧ 0 < K ∧
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      ∀ δ : ℝ, 0 < δ → δ ≤ t → ∀ W : ℝ × ℝ → ℝ × ℝ,
      let c := realizationCriticalParameter d
      let T := Metric.closedBall (0:ℝ × ℝ) δ ∩ {x | 0 ≤ x.1}
      (∀ x ∈ T, nativeBoundaryHorizontal c φ.toReal (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖) →
      ∀ r : ℝ, 0 < r → r < δ/8 →
        let Q := fun z : ℂ => (verticalPoleLogCoeff c φ.toReal (W (z.re,z.im)) - 1) *
          Real.log (physicalRadiusFlatDisplacement (W (z.re,z.im)))
        MemScaledHolder (complexHalfAnnulus r (2*r)) 4 α r Q ∧
        scaledHolderNorm (complexHalfAnnulus r (2*r)) 4 α r Q ≤ K*r^2*(1+|Real.log r|) := by
  obtain ⟨t,A,ht,hA,hcoeff⟩ := criticalBranch_verticalPoleLogCoeff_holder hα hα1
  obtain ⟨R,b,B,_,hb,hB,hlog⟩ := criticalBranch_nativeFlatLog_holder 4 hα hα1
  obtain ⟨ε,hε,hu⟩ := criticalBranch_inverseChoice_halfAnnulus_holder (K := 4) (by norm_num) 4 α
  let C := (2:ℝ)^(2*(4+1)) * (chartProductConstant 4 : ℝ)
  have hC : 0 < C := by
    have hp : 0 < (chartProductConstant 4 : ℝ) := by exact_mod_cast chartProductConstant_pos 4
    dsimp [C]
    positivity
  refine ⟨min t (min b ε),C*A*B,by positivity,by positivity,?_⟩
  intro d hd hdhalf φ δ hδ hdt W c T hw r hr hrd
  obtain ⟨hdt',hdb,hde⟩ := (show δ ≤ t ∧ δ ≤ b ∧ δ ≤ ε by simpa only [le_min_iff] using hdt)
  let H := nativeBoundaryHorizontal c φ.toReal
  let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
  let V := fun x : ℝ × ℝ => invFunOn (fun w => w+D w) (Metric.ball 0 R) (c⁻¹ • x)
  have hv := hlog d hd hdhalf φ r hr (by linarith)
  have hm : ∀ z ∈ complexHalfAnnulus r (2*r), (z.re,z.im) ∈ T := by
    intro z hz
    refine ⟨?_,hz.2⟩
    rw [mem_closedBall,dist_zero_right]
    have hh : ‖(z.re,z.im)‖ ≤ ‖z‖ := by
      simpa [Prod.norm_def,Real.norm_eq_abs] using
        (max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z))
    linarith [hz.1.2]
  have he := hu d hd hdhalf φ r hr (by linarith) V W hv.2.2
    (fun z hz => hw _ (hm z hz)) (fun _ q => Real.log (physicalRadiusFlatDisplacement q))
  have hc := hcoeff d hd hdhalf φ δ hδ hdt' W hw r hr hrd
  obtain ⟨hmem,hbound⟩ := complexHalfAnnulus_scaled_mul hr 4 hc.1 (he.1.mp hv.1)
  refine ⟨hmem,hbound.trans ?_⟩
  have hh := mul_le_mul hc.2 (he.2.symm.le.trans hv.2.1) ENNReal.toReal_nonneg (by positivity)
  exact (mul_assoc _ _ _).le.trans ((mul_le_mul_of_nonneg_left hh hC.le).trans (by
    apply le_of_eq
    ring))

/-- The literal vertical pole after subtraction of its native logarithm,
its full weighted angular tail and its exact diagonal constant. -/
def verticalPoleNativeRemainder (c : ℝ) (φ : Real.Angle) (q : ℝ × ℝ) : ℝ :=
  nativeBoundaryVerticalDenom c φ.toReal q *
    boundaryCylinderPolePullback c φ (Real.artanh c+q.1) q.2 -
  Real.log (physicalRadiusFlatDisplacement q) -
  nativeBoundaryVerticalDenom c φ.toReal q * (2*c-radialW (Real.artanh c+q.1)) *
    boundaryPoleNativeHalfTail 1 q -
  boundaryCylinderPoleRegularPart c φ (boundaryCylinderPoint c φ)

theorem verticalPoleNativeRemainder_split {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (φ : Real.Angle) (q : ℝ × ℝ) (hh : 0 ≤ q.1) (hne : q ≠ 0) (hq : ‖q‖ ≤ 1) :
    verticalPoleNativeRemainder c φ q =
      (verticalPoleLogCoeff c φ.toReal q - 1)*Real.log (physicalRadiusFlatDisplacement q) +
      (nativeBoundaryVerticalDenom c φ.toReal q * boundaryPoleRegularPart c q -
        boundaryCylinderPoleRegularPart c φ (boundaryCylinderPoint c φ)) := by
  have hpi : |q.2| < Real.pi :=
    ((show |q.2| ≤ ‖q‖ by simpa [Real.norm_eq_abs] using norm_snd_le q).trans hq).trans_lt
      (by linarith [Real.pi_gt_three])
  have hn : q.1 ≠ 0 ∨ (q.2 : Real.Angle) ≠ 0 := by
    by_contra! he
    have hr := Real.Angle.toReal_coe_eq_self_iff.mpr ⟨(abs_lt.mp hpi).1,(abs_lt.mp hpi).2.le⟩
    rw [he.2,Real.Angle.toReal_zero] at hr
    exact hne (Prod.ext he.1 hr.symm)
  rw [verticalPoleNativeRemainder,boundaryPoleRegularPart_identity hc hc1 φ q hh hpi.le hn,
    verticalPoleLogCoeff,physicalRadiusFlatDisplacement]
  ring

theorem criticalBranch_verticalPoleNativeRemainder_holder
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ t B K : ℝ, 0 < t ∧ 0 < B ∧ 0 < K ∧
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      ∀ δ : ℝ, 0 < δ → δ ≤ t → ∀ W : ℝ × ℝ → ℝ × ℝ,
      let c := realizationCriticalParameter d
      let T := Metric.closedBall (0:ℝ × ℝ) δ ∩ {x | 0 ≤ x.1}
      (∀ x ∈ T, nativeBoundaryHorizontal c φ.toReal (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖) →
      ∀ r : ℝ, 0 < r → r < δ/8 →
        let Q := fun z : ℂ => verticalPoleNativeRemainder c φ (W (z.re,z.im))
        MemScaledHolder (complexHalfAnnulus r (2*r)) 4 α r Q ∧
        scaledHolderNorm (complexHalfAnnulus r (2*r)) 4 α r Q ≤
          (B/(2*d)+K)*r^2*(1+|Real.log r|) := by
  obtain ⟨t,A,ht,hA,hlog⟩ := criticalBranch_verticalPoleLogProduct_holder hα hα1
  obtain ⟨s,B,K,hs,hB,hK,hreg⟩ := criticalBranch_verticalPoleRegular_diagonal_holder hα hα1
  obtain ⟨ε,hε,hside⟩ := criticalBranch_nativeBoundary_uniform_sides
  refine ⟨min (min t s) (min (ε/8) (1/4)),B,A+K,by positivity,hB,by positivity,?_⟩
  intro d hd hdhalf φ δ hδ hdt W c T hw r hr hrδ Q
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := (show (δ ≤ t ∧ δ ≤ s) ∧ δ ≤ ε/8 ∧ δ ≤ 1/4 by
    simpa only [le_min_iff] using hdt)
  have hl := hlog d hd hdhalf φ δ hδ h1 W hw r hr hrδ
  have hg := (hreg d hd hdhalf φ δ hδ h2 W hw 1).2.2 r hr hrδ
  simp only [abs_one,one_mul] at hg
  let S := complexHalfAnnulus r (2*r)
  have hu : UniqueDiffOn ℝ S := complexHalfAnnulus_uniqueDiffOn hr (by linarith)
  have hm := hl.1.add hg.1 hu
  have hb := (scaledHolderNorm_add_le hu hl.1 hg.1).trans (add_le_add hl.2 hg.2)
  let Y := fun z : ℂ => (verticalPoleLogCoeff c φ.toReal (W (z.re,z.im)) - 1) *
    Real.log (physicalRadiusFlatDisplacement (W (z.re,z.im))) +
    (nativeBoundaryVerticalDenom c φ.toReal (W (z.re,z.im)) *
      boundaryPoleRegularPart c (W (z.re,z.im)) -
      boundaryCylinderPoleRegularPart c φ (boundaryCylinderPoint c φ))
  have he : EqOn Y Q S := by
    intro z hz
    let x := (z.re,z.im)
    have hx : ‖x‖ ≤ δ := by
      have hh : ‖x‖ ≤ ‖z‖ := by
        simpa [x,Prod.norm_def,Real.norm_eq_abs] using
          (max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z))
      linarith [hz.1.2]
    obtain ⟨he,hn⟩ := hw x ⟨by simpa [mem_closedBall,dist_zero_right] using hx,hz.2⟩
    have hq : W x ∈ Metric.ball 0 ε := by rw [mem_ball,dist_zero_right]; linarith
    have hh : 0 ≤ (W x).1 := (hside d hd hdhalf φ _ hq).1.mp (by rw [he]; exact hz.2)
    have hne : W x ≠ 0 := by
      intro hn'
      obtain ⟨hf,hg⟩ := hw 0 (by simp [T,hδ.le])
      have hz0 : W 0 = 0 := norm_le_zero_iff.mp (by simpa using hg)
      rw [hn',← hz0,hf] at he
      have hez : z = 0 := Complex.ext (congrArg Prod.fst he.symm) (congrArg Prod.snd he.symm)
      exact (norm_pos_iff.mp (hr.trans_le hz.1.1)) hez
    have hc : 1/2 ≤ c := realizationCriticalParameter_ge_half hdhalf
    have hc1 : c < 1 := (realizationCriticalParameter_mem_Ioo
      (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)).2
    exact (verticalPoleNativeRemainder_split (by linarith : 0 < c) hc1 φ _ hh hne (by linarith)).symm
  refine ⟨MemScaledHolder.congr (f := Y) hm he,?_⟩
  exact (congrArg ENNReal.toReal (eScaledHolderNorm_congr S 4 α r he)).symm.le.trans
    (hb.trans (by apply le_of_eq; ring))


end SteklovLean.Realization.Finite
