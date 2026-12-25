module

public import SteklovLean.Realization.Finite.ArticleCatenoidTail
public import SteklovLean.Realization.Finite.StackingGapRegularEstimate
public import SteklovLean.Realization.Finite.StackingMarkedPole

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
local notation "cₛ" => (4/5 : ℝ)

/-- Full vertical expansion at a stacking centre in the article's polar
coordinates. The constants use only the angular separation and exponent.
The estimate retains the actual height and absolute neighbouring masses. -/
theorem stackingVerticalHalfGap_article_holder {l b α : ℝ}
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
      let mass := ∑ k, |stackingOtherWeight ell n waist i j k|
      let Q := fun ξ : ℂ =>
        let x := (ξ.re,ξ.im)
        stackingVerticalHalfGapPullback ell n angle waist alpha i j (W x) -
        articleCatenoidLogTail a ‖ξ‖ -
        a*articleBridgeHalfTailCorrection 1 ‖ξ‖ (Complex.arg ξ) -
        (a*stackingForce ell n angle waist alpha i j/cₛ)*ξ.im
      ∀ r : ℝ, 0 < r → r < δ/8 →
        MemScaledHolder (complexHalfAnnulus r (2*r)) 4 α r Q ∧
        scaledHolderNorm (complexHalfAnnulus r (2*r)) 4 α r Q ≤
          C*(|stackingHalfGapHeight alpha i|+mass+a*(1+|Real.log r|))*r^2 := by
  obtain ⟨W,t,J,ht,hJ,hs,h0,hmap,hreg⟩ :=
    stackingVerticalHalfGap_regular_holder hl hb hα hα1
  have hinv : ∀ᶠ x in 𝓝 (0:ℝ × ℝ), nativeBoundaryHorizontal cₛ 0 (W x) = x := by
    filter_upwards [Metric.closedBall_mem_nhds (0:ℝ × ℝ) ht] with x hx
    exact (hmap 0 x hx).1
  obtain ⟨ε,K,hε,hK,hpole⟩ := fixedAnnulus_markedPole_holder
    (by norm_num : 1/2 ≤ cₛ) (by norm_num) (by norm_num [criticality])
    W hs.continuousAt h0 hinv 4 le_rfl hα hα1
  refine ⟨W,min t ε,J+K,by positivity,by positivity,hs,h0,
    fun θ x hx => hmap θ x (closedBall_subset_closedBall (min_le_left _ _) hx),?_⟩
  intro ell n angle waist alpha i j hi ha hh ψ hψ hsep a mass Q r hr hrd
  let S := complexHalfAnnulus r (2*r)
  let θ := angle i j
  let P := fun ξ : ℂ => verticalPolePhysicalRemainder cₛ θ (ξ.re,ξ.im) (W (ξ.re,ξ.im))
  let R := fun ξ : ℂ =>
    let x := (ξ.re,ξ.im)
    stackingVerticalHalfGapPullback ell n angle waist alpha i j (W x) -
    a*Real.log (2*physicalRadiusFlatDisplacement x/a) -
    a*boundaryPoleNativeHalfTail 1 x -
    (a*stackingForce ell n angle waist alpha i j/cₛ)*ξ.im - a*P ξ
  have hu := complexHalfAnnulus_uniqueDiffOn hr (by linarith : r < 2*r)
  have hR : MemScaledHolder S 4 α r R ∧ scaledHolderNorm S 4 α r R ≤
      J*(|stackingHalfGapHeight alpha i|+mass)*r^2 :=
    hreg ell n angle waist alpha i j hi ha hh ψ hψ hsep r hr (by linarith [min_le_left t ε])
  have hP : MemScaledHolder S 4 α r P ∧ scaledHolderNorm S 4 α r P ≤
      K*r^2*(1+|Real.log r|) := hpole θ r hr (by linarith [min_le_right t ε])
  have he : EqOn (R + a • P) Q S := by
    intro ξ hξ
    have hne : ξ ≠ 0 := norm_pos_iff.mp (hr.trans_le hξ.1.1)
    have hx : (ξ.re,ξ.im) ≠ (0,0) :=
      fun h => hne (Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    have hnorm : physicalRadiusFlatDisplacement (ξ.re,ξ.im) = ‖ξ‖ := by
      simp [physicalRadiusFlatDisplacement,Complex.norm_eq_sqrt_sq_add_sq]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,R,Q,articleCatenoidLogTail,sub_add_cancel]
    rw [boundaryPoleNativeHalfTail_eq_closed_polar (ξ.re,ξ.im) hξ.2 hx,
      physicalHalfAngle_eq_complexArg (z := ξ) hξ.2 hne,hnorm,
      show 2*‖ξ‖/a = 2/a*‖ξ‖ by ring]
  have hsm := hP.1.const_smul hu a
  refine ⟨(hR.1.add hsm hu).congr he,?_⟩
  have hnorm : scaledHolderNorm S 4 α r (R + a • P) = scaledHolderNorm S 4 α r Q :=
    congrArg ENNReal.toReal (eScaledHolderNorm_congr S 4 α r he)
  rw [← hnorm]
  apply (scaledHolderNorm_add_le hu hR.1 hsm).trans
  rw [scaledHolderNorm_smul S hu hP.1,Real.norm_eq_abs,abs_of_pos (show 0 < a from ha)]
  apply (add_le_add hR.2 (mul_le_mul_of_nonneg_left hP.2 ha.le)).trans
  have hm : 0 ≤ mass := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have ha' : 0 < a := ha
  linarith only [show 0 ≤ J*a*(1+|Real.log r|)*r^2 by positivity,
    show 0 ≤ K*(|stackingHalfGapHeight alpha i|+mass)*r^2 by positivity]


end SteklovLean.Realization.Finite
