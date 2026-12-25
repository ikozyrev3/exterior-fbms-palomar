module

public import SteklovLean.Realization.Finite.BoundaryVerticalLogProduct
public import SteklovLean.Realization.Finite.BoundaryVerticalTailWeight

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- The selected vertical pole with physical angular profile and native
log radius. The diagonal value is the one used by the height equation. -/
def verticalPolePhysicalTailRemainder (c : ℝ) (φ : Real.Angle) (x q : ℝ × ℝ) : ℝ :=
  nativeBoundaryVerticalDenom c φ.toReal q *
    boundaryCylinderPolePullback c φ (Real.artanh c+q.1) q.2 -
  Real.log (physicalRadiusFlatDisplacement q) - boundaryPoleNativeHalfTail 1 x -
  boundaryCylinderPoleRegularPart c φ (boundaryCylinderPoint c φ)

theorem criticalBranch_verticalPolePhysicalTail_holder
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ t B K : ℝ, 0 < t ∧ 0 < B ∧ 0 < K ∧
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      ∀ δ : ℝ, 0 < δ → δ ≤ t → ∀ W : ℝ × ℝ → ℝ × ℝ,
      let c := realizationCriticalParameter d
      let T := Metric.closedBall (0:ℝ × ℝ) δ ∩ {x | 0 ≤ x.1}
      (∀ x ∈ T, nativeBoundaryHorizontal c φ.toReal (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖) →
      ∀ r : ℝ, 0 < r → r < δ/8 →
        let Q := fun z : ℂ => verticalPolePhysicalTailRemainder c φ (z.re,z.im) (W (z.re,z.im))
        MemScaledHolder (complexHalfAnnulus r (2*r)) 4 α r Q ∧
        scaledHolderNorm (complexHalfAnnulus r (2*r)) 4 α r Q ≤
          (B/(2*d)+K)*r^2*(1+|Real.log r|) := by
  obtain ⟨t,B,K,ht,hB,hK,hpole⟩ := criticalBranch_verticalPoleNativeRemainder_holder hα hα1
  obtain ⟨s,A,hs,hA,htail⟩ := criticalBranch_verticalTail_physical_holder 4 hα hα1
  refine ⟨min t s,B,K+A,by positivity,hB,by positivity,?_⟩
  intro d hd hdhalf φ δ hδ hdt W c T hw r hr hrδ Q
  obtain ⟨h1,h2⟩ := le_min_iff.mp hdt
  have hp := hpole d hd hdhalf φ δ hδ h1 W hw r hr hrδ
  let S := complexHalfAnnulus r (2*r)
  have hu : UniqueDiffOn ℝ S := complexHalfAnnulus_uniqueDiffOn hr (by linarith)
  have hm : ∀ z ∈ S, (z.re,z.im) ∈ T := by
    intro z hz
    refine ⟨?_,hz.2⟩
    rw [mem_closedBall,dist_zero_right]
    have hh : ‖(z.re,z.im)‖ ≤ ‖z‖ := by
      simpa [Prod.norm_def,Real.norm_eq_abs] using
        (max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z))
    linarith [hz.1.2]
  have ha := htail d hd hdhalf φ r hr (by linarith) W (fun z hz => hw _ (hm z hz))
  have he : Q = (fun z : ℂ => verticalPoleNativeRemainder c φ (W (z.re,z.im))) +
      (fun z : ℂ => verticalTailWeight c φ.toReal (W (z.re,z.im)) *
        boundaryPoleNativeHalfTail 1 (W (z.re,z.im)) - boundaryPoleNativeHalfTail 1 (z.re,z.im)) := by
    funext z
    simp only [Q,verticalPolePhysicalTailRemainder,Pi.add_apply,verticalPoleNativeRemainder,
      verticalTailWeight]
    ring
  rw [he]
  have hb := ha.2.trans (le_mul_of_one_le_right (by positivity)
    (by simp : 1 ≤ 1+|Real.log r|))
  exact ⟨hp.1.add ha.1 hu,(scaledHolderNorm_add_le hu hp.1 ha.1).trans
    ((add_le_add hp.2 hb).trans (by apply le_of_eq; ring))⟩


end SteklovLean.Realization.Finite
