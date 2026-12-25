module

public import SteklovLean.Realization.Finite.ArticleCatenoidTail
public import SteklovLean.Realization.Finite.BoundaryArticleMatchingScales
public import SteklovLean.Realization.Finite.BoundaryForceBallFullHolder
public import SteklovLean.Realization.Finite.GenusZeroMatchingData

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- At every dihedral boundary centre the physical vertical gap has
the article's polar correction and no first harmonic. The closed physical
half-annuli include both edges and the full matching interval. -/
theorem genusZero_articleHalfGap_matching_window
    (b : ℕ) [NeZero b] {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ R δ C : ℝ, 0 < R ∧ 0 < δ ∧ 0 < C ∧
      ∀ N : ℕ, 0 < N → ∀ L B : ℝ, 1 ≤ L → 0 < B →
      ∀ᶠ d : ℝ in 𝓝[>] 0,
        let A := genusZeroNativeData b d
        let a := genusZeroWaist b d
        let s := |Real.log a|
        let Rₘ := articleInitialErrorMatchingRadius a
        0 < a ∧ a < 1 ∧ 1 ≤ s ∧ 0 < Rₘ ∧
        L*Rₘ ≤ (s^N)⁻¹/B ∧ (s^N)⁻¹/B < min (δ/8) 1 ∧
        ∀ j : ZMod b,
        let c := realizationCriticalParameter d
        let θ := A.boundaryAngle j
        let H := nativeBoundaryHorizontal c (Real.Angle.toReal θ)
        let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
        let W := fun x : ℝ × ℝ => invFunOn (fun w => w+D w) (Metric.ball 0 R) (c⁻¹ • x)
        let Q := fun ξ : ℂ => finiteDoublingVerticalHalfGapPullback (Real.Angle.toReal θ)
            a d A (W (ξ.re,ξ.im)) -
          articleCatenoidLogTail a ‖ξ‖ -
          a*articleBridgeHalfTailCorrection 1 ‖ξ‖ (Complex.arg ξ)
        finiteDoublingBoundaryForce d A j = 0 ∧
        (∀ x ∈ Metric.closedBall (0:ℝ × ℝ) δ, 0 ≤ x.1 →
          H (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖ ∧ 0 ≤ (W x).1) ∧
        ∀ r : ℝ, Rₘ/L ≤ r → r ≤ (s^N)⁻¹/B →
          MemScaledHolder (complexHalfAnnulus r (2*r)) 4 α r Q ∧
          scaledHolderNorm (complexHalfAnnulus r (2*r)) 4 α r Q ≤
            a*(C*(4+2*Real.log L)*s^2*r^2) := by
  obtain ⟨M,l₀,bnd,hM,hl,hb,hdata⟩ := genusZero_matching_data b
  obtain ⟨R,δ,C,hR,hδ,hC,hbound⟩ :=
    matchedBoundaryPhysicalHalfGap_holder hα hα1 hM (genusZeroGamma_pos b) hl hb
  refine ⟨R,δ,C,hR,hδ,hC,?_⟩
  intro N hN L B hL hB
  have hlim : Tendsto (genusZeroWaist b) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨genusZeroWaist_tendsto_zero b,
      Eventually.of_forall (fun d => genusZeroWaist_pos b d)⟩
  filter_upwards [hdata,hlim.eventually (articleMatchingRadius_window N hN hL hB
    (show 0 < δ/8 by positivity))] with d hf hwin
  intro A a s Rₘ
  obtain ⟨ha,ha1,hs,hm,hlow,hhigh⟩ := hwin
  obtain ⟨hd,hdhalf,hbase,hbg,hheight,hj⟩ := hf
  have hest := hbound hd hdhalf ha hbase A
  have hall := hest (by
    refine ⟨fun i => Fin.elim0 i,hbg,genusZeroNativeData_boundary_injective b d,hheight,?_⟩
    intro j
    obtain ⟨hf0,hmass,hangles⟩ := hj j
    change finiteDoublingBoundaryForce d A j = 0 at hf0
    rw [hf0]
    refine ⟨by norm_num [A,genusZeroNativeData],by norm_num [A,genusZeroNativeData],
      by simpa using sq_nonneg d,?_,hangles⟩
    simpa [A,genusZeroNativeData] using hmass)
  refine ⟨ha,ha1,hs,hm,hlow,hhigh,?_⟩
  intro j c θ H D W Q
  have hzero : finiteDoublingBoundaryForce d A j = 0 := (hj j).1
  obtain ⟨_,_,hw,hann⟩ := hall j
  refine ⟨hzero,hw,?_⟩
  intro r hlo hhi
  have hr := (div_pos hm (show 0 < L by linarith)).trans_le hlo
  have hr' := hhi.trans_lt hhigh
  have hh := hann r hr (hr'.trans_le (min_le_left _ _))
  have hwgt : A.boundaryWeight j = 1 := rfl
  dsimp only at hh
  simp only [hwgt,hzero,mul_one,mul_zero,zero_mul,sub_zero] at hh
  let S := complexHalfAnnulus r (2*r)
  let P := fun ξ : ℂ => finiteDoublingVerticalHalfGapPullback (Real.Angle.toReal θ)
      a d A (W (ξ.re,ξ.im)) -
    a*Real.log (2*physicalRadiusFlatDisplacement (ξ.re,ξ.im)/a) -
    a*boundaryPoleNativeHalfTail 1 (ξ.re,ξ.im)
  have he : EqOn P Q S := by
    intro ξ hξ
    have hne : ξ ≠ 0 := norm_pos_iff.mp (hr.trans_le hξ.1.1)
    have hx : (ξ.re,ξ.im) ≠ (0,0) :=
      fun h => hne (Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    have hnorm : physicalRadiusFlatDisplacement (ξ.re,ξ.im) = ‖ξ‖ := by
      simp [physicalRadiusFlatDisplacement,Complex.norm_eq_sqrt_sq_add_sq]
    dsimp only [P,Q,articleCatenoidLogTail]
    rw [boundaryPoleNativeHalfTail_eq_closed_polar (ξ.re,ξ.im) hξ.2 hx,
      physicalHalfAngle_eq_complexArg (z := ξ) hξ.2 hne,hnorm,
      show 2*‖ξ‖/a = 2/a*‖ξ‖ by ring]
  have hn : scaledHolderNorm S 4 α r P = scaledHolderNorm S 4 α r Q :=
    congrArg ENNReal.toReal (eScaledHolderNorm_congr S 4 α r he)
  refine ⟨hh.1.congr he,hn.symm.le.trans (hh.2.trans ?_)⟩
  have hlog := articleMatchingRadius_log_loss ha hs hL hlo (hr'.le.trans (min_le_right _ _))
  change (1+s)*(1+|Real.log r|) ≤ (4+2*Real.log L)*s^2 at hlog
  change a*(C*(1+s)*r^2*(1+|Real.log r|)) ≤ _
  apply mul_le_mul_of_nonneg_left _ ha.le
  linarith only [mul_le_mul_of_nonneg_left hlog (show 0 ≤ C*r^2 by positivity)]


end SteklovLean.Realization.Finite
