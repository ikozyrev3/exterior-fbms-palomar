module

public import SteklovLean.Realization.Finite.StackingRegularHolder
public import SteklovLean.Realization.Finite.StackingVerticalGap

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
local notation "cₛ" => (4/5 : ℝ)

/-- Uniform quadratic bound for the whole stacking remainder after
removing the marked pole's own physical error. The masses are unscaled
and include the two neighbouring interfaces with their half factors. -/
theorem stackingVerticalHalfGap_regular_holder {l b α : ℝ}
    (hl : 0 < l) (hb : b < 2*Real.pi) (hα : 0 < α) (hα1 : α < 1) :
    ∃ (W : ℝ × ℝ → ℝ × ℝ) (δ C : ℝ), 0 < δ ∧ 0 < C ∧
      ContDiffAt ℝ ∞ W 0 ∧ W 0 = 0 ∧
      (∀ θ : ℝ, ∀ x ∈ Metric.closedBall (0:ℝ × ℝ) δ,
        nativeBoundaryHorizontal cₛ θ (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖ ∧
        (0 ≤ (W x).1 ↔ 0 ≤ x.1) ∧ (0 < (W x).1 ↔ 0 < x.1)) ∧
      ∀ (ell : ℕ) (n : ℕ → ℕ) (angle : (k : ℕ) → Fin (n k) → Real.Angle)
        (waist : (k : ℕ) → Fin (n k) → ℝ) (alpha : ℕ → ℝ) (i : ℕ) (j : Fin (n i)),
      0 < i ∧ i < ell → 0 < waist i j → stackingHeightResidual ell n angle waist alpha i j = 0 →
      ∀ ψ : StackingOtherSources ell n i j → ℝ,
      (∀ k, stackingOtherAngle ell n angle i j k+(ψ k : Real.Angle) = angle i j) →
      (∀ k, ψ k ∈ Icc l b) →
      let a := waist i j
      let θ := angle i j
      let mass := ∑ k, |stackingOtherWeight ell n waist i j k|
      let Q := fun ξ : ℂ =>
        let x := (ξ.re,ξ.im)
        stackingVerticalHalfGapPullback ell n angle waist alpha i j (W x) -
        a*Real.log (2*physicalRadiusFlatDisplacement x/a) -
        a*boundaryPoleNativeHalfTail 1 x -
        (a*stackingForce ell n angle waist alpha i j/cₛ)*ξ.im -
        a*verticalPolePhysicalRemainder cₛ θ x (W x)
      ∀ r : ℝ, 0 < r → r < δ/8 →
        MemScaledHolder (complexHalfAnnulus r (2*r)) 4 α r Q ∧
        scaledHolderNorm (complexHalfAnnulus r (2*r)) 4 α r Q ≤
          C*(|stackingHalfGapHeight alpha i|+mass)*r^2 := by
  have hc : 1/2 ≤ cₛ := by norm_num
  have hc1 : cₛ < 1 := by norm_num
  obtain ⟨W,η,hη,hW,hw,_,hinv⟩ := fixedAnnulus_physical_inverse hc hc1
  obtain ⟨t,J,ht,hJ,hbg⟩ :=
    fixedAnnulus_background_physical_holder (by norm_num : 0 < cₛ) hc1 hα hα1 W hW hw
  obtain ⟨s,K,hs,hK,hsep⟩ := fixedAnnulus_separated_physical_holder hc hc1
    (by norm_num [criticality]) hl hb hα hα1 hη W hW (fun x hx =>
      ⟨(hinv 0 x hx).1,(hinv 0 x hx).2.1,(hinv 0 x hx).2.2.1⟩)
  let δ := min η (min t s)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨hδη,hδt,hδs⟩ : δ ≤ η ∧ δ ≤ t ∧ δ ≤ s := by simp [δ]
  have hmap := fun θ x (hx : x ∈ Metric.closedBall (0:ℝ × ℝ) δ) =>
    hinv θ x (closedBall_subset_closedBall hδη hx)
  refine ⟨W,δ,J+K,hδ,by positivity,hW,hw,hmap,?_⟩
  intro ell n angle waist alpha i j hi ha hh ψ hψ hψ' a θ mass Q r hr hrd
  let v := stackingOtherAngle ell n angle i j
  let z := stackingOtherWeight ell n waist i j
  have hn (k) : angle i j ≠ v k := by
    intro he
    apply separatedAngle_nonzero hl hb (hψ' k)
    have he' : v k + (ψ k : Real.Angle) = v k := (hψ k).trans he
    exact add_left_cancel (he'.trans (add_zero _).symm)
  have hid := stackingVerticalHalfGap_three_remainders ell n angle waist alpha i j hi ha hh
    (fun k h => hn (.inl ⟨k,h⟩)) (fun h k => hn (.inr (.inl ⟨k,h⟩)))
    (fun h k => hn (.inr (.inr ⟨k,h⟩))) ψ hψ
  let S := complexHalfAnnulus r (2*r)
  have hS : UniqueDiffOn ℝ S := complexHalfAnnulus_uniqueDiffOn hr (by linarith)
  let N := fun ξ : ℂ => nativeBoundaryVerticalDenom cₛ θ.toReal (W (ξ.re,ξ.im))
  let U := fun ξ : ℂ => N ξ * upsilon cₛ (Real.artanh cₛ+(W (ξ.re,ξ.im)).1)-1
  let F := nativeSeparatedBoundarySum (c := cₛ) θ v z
  let T := ∑ k, z k * deriv (fun y => boundaryCylinderPolePullback cₛ (v k) (Real.artanh cₛ) y) (ψ k)
  let V := fun ξ : ℂ => N ξ*F (W (ξ.re,ξ.im))-(F 0+(cₛ⁻¹*T)*ξ.im)
  let h := stackingHalfGapHeight alpha i
  have hu : MemScaledHolder S 4 α r U ∧ scaledHolderNorm S 4 α r U ≤ J*r^2 :=
    hbg θ r hr (by linarith)
  have hv : MemScaledHolder S 4 α r V ∧ scaledHolderNorm S 4 α r V ≤ K*mass*r^2 :=
    hsep θ v ψ z hψ hψ' r hr (by linarith)
  have he : EqOn (h • U + V) Q S := by
    intro ξ hξ
    let x := (ξ.re,ξ.im)
    have hx : ‖x‖ ≤ ‖ξ‖ := by
      simpa [x,Prod.norm_def,Real.norm_eq_abs] using
        (max_le (Complex.abs_re_le_norm ξ) (Complex.abs_im_le_norm ξ))
    have hxδ : x ∈ Metric.closedBall 0 δ := by
      rw [Metric.mem_closedBall,dist_zero_right]
      linarith [hξ.1.2]
    have hx0 : x ≠ 0 := by
      intro h0
      exact (norm_pos_iff.mp (hr.trans_le hξ.1.1))
        (Complex.ext (congrArg Prod.fst h0) (congrArg Prod.snd h0))
    have heq := hid x (W x) ((hmap 0 x hxδ).2.2.1.mpr hξ.2) hx0
    change h*U ξ + V ξ = _ - a*verticalPolePhysicalRemainder cₛ θ x (W x)
    rw [heq]
    change h*U ξ + V ξ = a*verticalPolePhysicalRemainder cₛ θ x (W x) + h*U ξ + V ξ - _
    ring
  have hsU := hu.1.const_smul hS h
  refine ⟨(hsU.add hv.1 hS).congr he,?_⟩
  have heq := congrArg ENNReal.toReal (eScaledHolderNorm_congr S 4 α r he)
  change scaledHolderNorm S 4 α r (h • U + V) = scaledHolderNorm S 4 α r Q at heq
  rw [← heq]
  apply (scaledHolderNorm_add_le hS hsU hv.1).trans
  rw [scaledHolderNorm_smul S hS hu.1,Real.norm_eq_abs]
  apply (add_le_add (mul_le_mul_of_nonneg_left hu.2 (abs_nonneg h)) hv.2).trans
  have hm : 0 ≤ mass := Finset.sum_nonneg fun _ _ => abs_nonneg _
  change |h| *(J*r^2)+K*mass*r^2 ≤ (J+K)*(|h|+mass)*r^2
  linarith only [show 0 ≤ K*|h| *r^2 by positivity,show 0 ≤ J*mass*r^2 by positivity]


end SteklovLean.Realization.Finite
