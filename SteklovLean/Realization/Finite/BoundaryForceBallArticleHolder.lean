module

public import SteklovLean.Realization.Finite.ArticleCatenoidTail
public import SteklovLean.Realization.Finite.BoundaryForceBallFullHolder

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- The complete physical half-gap expansion at every boundary centre of
the matched doubling family. The same inverse works for all four fields,
every radius, and both straight edges of each closed half-annulus. -/
theorem forceBall_articleHalfGap_scaled_holder_with_limit
    (γ b : ℕ) [NeZero γ] [NeZero b] {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ r₀ R δ C : ℝ, 0 < r₀ ∧ r₀ = ForceBallField.branchRadius γ b ∧ 0 < R ∧ 0 < δ ∧ 0 < C ∧
      Tendsto (fun d => ForceBallField.waist γ b r₀ d 0) (𝓝[>] 0) (𝓝[>] 0) ∧
      ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
        ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
          z.1 = ForceBallField.input γ b r₀ d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        let A := criticalFiniteDoublingData d z.1 z.2.2.2
        let τ := ForceBallField.waist γ b r₀ d F
        let τ₀ := ForceBallField.waist γ b r₀ d 0
        ∀ j : ZMod b,
        let c := realizationCriticalParameter d
        let θ := A.boundaryAngle j
        let a := τ*A.boundaryWeight j
        let H := nativeBoundaryHorizontal c (Real.Angle.toReal θ)
        let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
        let W := fun x : ℝ × ℝ => invFunOn (fun w => w+D w) (Metric.ball 0 R) (c⁻¹ • x)
        let Q := fun ξ : ℂ => finiteDoublingVerticalHalfGapPullback (Real.Angle.toReal θ)
            τ d A (W (ξ.re,ξ.im)) -
          articleCatenoidLogTail a ‖ξ‖ -
          a*articleBridgeHalfTailCorrection 1 ‖ξ‖ (Complex.arg ξ) -
          (a*finiteDoublingBoundaryForce d A j/c)*ξ.im
        0 < a ∧ |finiteDoublingBoundaryForce d A j| ≤ d^2 ∧
        (∀ x ∈ Metric.closedBall (0:ℝ × ℝ) δ, 0 ≤ x.1 →
          H (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖ ∧ 0 ≤ (W x).1) ∧
        ∀ r : ℝ, 0 < r → r < δ/8 →
          MemScaledHolder (complexHalfAnnulus r (2*r)) 4 α r Q ∧
          scaledHolderNorm (complexHalfAnnulus r (2*r)) 4 α r Q ≤
            a*(C*(1+|Real.log τ₀|)*r^2*(1+|Real.log r|)) := by
  obtain ⟨r₀,R,δ,C,hr₀,hchosen,hR,hδ,hC,hlim,hfamily⟩ := forceBall_matchedPhysicalHalfGap_holder_with_limit γ b hα hα1
  refine ⟨r₀,R,δ,C,hr₀,hchosen,hR,hδ,hC,hlim,?_⟩
  filter_upwards [hfamily] with d hf F hF
  obtain ⟨z,hz,hres,hbranch⟩ := hf F hF
  refine ⟨z,hz,hres,?_⟩
  intro A τ τ₀ j c θ a H D W Q
  obtain ⟨ha,hforce,hw,hest⟩ := hbranch j
  refine ⟨ha,hforce,hw,?_⟩
  intro r hr hrd
  let S := complexHalfAnnulus r (2*r)
  let P := fun ξ : ℂ => finiteDoublingVerticalHalfGapPullback (Real.Angle.toReal θ)
      τ d A (W (ξ.re,ξ.im)) -
    a*Real.log (2*physicalRadiusFlatDisplacement (ξ.re,ξ.im)/a) -
    a*boundaryPoleNativeHalfTail 1 (ξ.re,ξ.im) -
    (a*c⁻¹*finiteDoublingBoundaryForce d A j)*ξ.im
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
    ring
  have hh := hest r hr hrd
  have hn : scaledHolderNorm S 4 α r P = scaledHolderNorm S 4 α r Q :=
    congrArg ENNReal.toReal (eScaledHolderNorm_congr S 4 α r he)
  exact ⟨hh.1.congr he,hn.symm.le.trans hh.2⟩


end SteklovLean.Realization.Finite
