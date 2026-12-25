module

public import SteklovLean.Realization.Finite.BoundaryCriticalBackgroundUniformHolder
public import SteklovLean.Realization.Finite.BoundaryCriticalInverseUniqueness

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false

/-- The background estimate holds on any controlled right inverse, with
the same threshold for every choice of inverse and angle. -/
theorem criticalBranch_verticalBackground_any_inverse_holder
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ t J : ℝ, 0 < t ∧ 0 < J ∧
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ θ : Real.Angle,
      ∀ δ : ℝ, 0 < δ → δ ≤ t → ∀ W : ℝ × ℝ → ℝ × ℝ,
      let c := realizationCriticalParameter d
      let T := Metric.closedBall (0:ℝ × ℝ) δ ∩ {x | 0 ≤ x.1}
      (∀ x ∈ T, nativeBoundaryHorizontal c θ.toReal (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖) →
      ∀ r : ℝ, 0 < r → r < δ/8 →
        let Q := fun z : ℂ => nativeBoundaryVerticalDenom c θ.toReal (W (z.re,z.im))*
          upsilon c (Real.artanh c+(W (z.re,z.im)).1)-1
        MemScaledHolder (complexHalfAnnulus r (2*r)) 4 α r Q ∧
        scaledHolderNorm (complexHalfAnnulus r (2*r)) 4 α r Q ≤ J*r^2 := by
  obtain ⟨R,s,J,_,hs,hJ,hbg⟩ := criticalBranch_verticalBackground_physical_uniform_holder hα hα1
  obtain ⟨ε,hε,hu⟩ := criticalBranch_physical_rightInverses_uniform_unique (K := 4) (by norm_num)
  refine ⟨min s ε,J,by positivity,hJ,?_⟩
  intro d hd hd' θ δ hδ ht W c T hw r hr hr' Q
  obtain ⟨hs',hε'⟩ := le_min_iff.mp ht
  let H := nativeBoundaryHorizontal c θ.toReal
  let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
  let V := fun x : ℝ × ℝ => invFunOn (fun w => w+D w) (Metric.ball 0 R) (c⁻¹ • x)
  let P := fun z : ℂ => nativeBoundaryVerticalDenom c θ.toReal (V (z.re,z.im))*
    upsilon c (Real.artanh c+(V (z.re,z.im)).1)-1
  let S := complexHalfAnnulus r (2*r)
  obtain ⟨hm,hn,hv⟩ := hbg d hd hd' θ r hr (by linarith)
  have heq : EqOn P Q S := by
    intro z hz
    let x := (z.re,z.im)
    have hx : ‖x‖ ≤ ‖z‖ := by
      simpa [x,Prod.norm_def,Real.norm_eq_abs] using
        (max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z))
    have hxδ : ‖x‖ < δ := by linarith [hz.1.2]
    have hh := hw x ⟨by simpa [Metric.mem_closedBall] using hxδ.le,hz.2⟩
    have hg := hv z hz
    have he := hu d hd hd' θ x (V x) (W x) (hxδ.trans_le hε') hg.2 hh.2 hg.1 hh.1
    dsimp only [x] at he
    dsimp only [P,Q]
    rw [he]
  exact ⟨hm.congr heq,(congrArg ENNReal.toReal (eScaledHolderNorm_congr S 4 α r heq)).symm.le.trans hn⟩


end SteklovLean.Realization.Finite
