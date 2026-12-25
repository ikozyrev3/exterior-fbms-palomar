module

public import SteklovLean.Realization.Finite.ArticleReferenceWaist
public import SteklovLean.Realization.Finite.BoundaryFiniteHalfDiskAssembly
public import SteklovLean.Realization.Finite.ExactFullRegularPartChart

@[expose] public section

/-! Physical waists, regular parts, half gaps and forces in the normalization by the
waist scale at zero force. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.ForceBallField

section
variable {γ b : ℕ} [NeZero γ] [NeZero b] {d : ℝ}
  (z : AdmissibleCriticalDoublingCoordinates γ b d)

theorem reference_mul (x : ℝ) :
    referenceWaist γ b d * (finiteDoublingWaistScale (doublingVarsigma z.val) d /
      referenceWaist γ b d * x) = finiteDoublingWaistScale (doublingVarsigma z.val) d * x := by
  rw [← mul_assoc,mul_div_cancel₀ _ (referenceWaist_pos γ b d).ne']

theorem reference_ratio_ne :
    finiteDoublingWaistScale (doublingVarsigma z.val) d / referenceWaist γ b d ≠ 0 :=
  (div_pos (finiteDoublingWaistScale_pos _ _) (referenceWaist_pos γ b d)).ne'

theorem reference_fullWaist (i : ZMod γ) :
    finiteDoublingWaistScale (doublingVarsigma z.val) d *
      (criticalFiniteDoublingData d z.val z.property.2.2).fullWeight i =
      referenceWaist γ b d * (referenceData γ b d z).fullWeight i := (reference_mul z _).symm

theorem reference_fullPole (i : ZMod γ) :
    (criticalFiniteDoublingData d z.val z.property.2.2).fullPole i =
      (referenceData γ b d z).fullPole i := rfl

theorem reference_boundaryWaist (j : ZMod b) :
    finiteDoublingWaistScale (doublingVarsigma z.val) d *
      (criticalFiniteDoublingData d z.val z.property.2.2).boundaryWeight j =
      referenceWaist γ b d * (referenceData γ b d z).boundaryWeight j := (reference_mul z _).symm

theorem reference_chartLift (i : ZMod γ) (y : ℝ × ℝ) :
    finiteDoublingWaistScale (doublingVarsigma z.val) d * finiteDoublingFullRegularPartChartLift d
      (criticalFiniteDoublingData d z.val z.property.2.2) i y =
      referenceWaist γ b d * finiteDoublingFullRegularPartChartLift d (referenceData γ b d z) i y := by
  unfold finiteDoublingFullRegularPartChartLift
  split_ifs
  · unfold referenceData
    rw [fullRegularPart_rescale,reference_mul]
  · simp

theorem reference_radialForce (i : ZMod γ) :
    finiteDoublingFullRadialForce d (criticalFiniteDoublingData d z.val z.property.2.2) i =
      finiteDoublingFullRadialForce d (referenceData γ b d z) i :=
  (fullRadialForce_rescale _ d (reference_ratio_ne z) i).symm

theorem reference_angularForce (i : ZMod γ) :
    finiteDoublingFullAngularForce d (criticalFiniteDoublingData d z.val z.property.2.2) i =
      finiteDoublingFullAngularForce d (referenceData γ b d z) i :=
  (fullAngularForce_rescale _ d (reference_ratio_ne z) i).symm

theorem reference_boundaryForce (j : ZMod b) :
    finiteDoublingBoundaryForce d (criticalFiniteDoublingData d z.val z.property.2.2) j =
      finiteDoublingBoundaryForce d (referenceData γ b d z) j :=
  (boundaryForce_rescale _ d (reference_ratio_ne z) j).symm

theorem reference_halfGap (θ : ℝ) :
    finiteDoublingVerticalHalfGapPullback θ (finiteDoublingWaistScale (doublingVarsigma z.val) d) d
      (criticalFiniteDoublingData d z.val z.property.2.2) =
      finiteDoublingVerticalHalfGapPullback θ (referenceWaist γ b d) d (referenceData γ b d z) := by
  funext u
  unfold finiteDoublingVerticalHalfGapPullback finiteDoublingBridgeUpperGraph
    finiteDoublingBridgeLowerGraph
  simp only [referenceData_field]
end

variable (γ b : ℕ) [NeZero γ] [NeZero b]

theorem reference_weights :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
    ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      (∀ i, 1/2 ≤ (referenceData γ b d z).fullWeight i ∧ (referenceData γ b d z).fullWeight i ≤ 2) ∧
      ∀ j, 1/4 ≤ (referenceData γ b d z).boundaryWeight j ∧
        (referenceData γ b d z).boundaryWeight j ≤ 2 := by
  obtain ⟨e,he,H⟩ := reference_deviation γ b
  filter_upwards [H,he.eventually_lt_const (show (0:ℝ) < 1/10 by norm_num)] with d h small F hF z hz
  have dev := h F hF z hz
  have q := doublingCoordinateDifference_abs_le (referenceCoordinates γ b d z.val)
    (regularPolygonDoublingCoordinates γ b)
  constructor
  · intro i
    have h := abs_lt.mp ((q.2.2.1 i).trans_lt (dev.trans_lt small))
    change -(1/10) < (referenceData γ b d z).fullWeight i - 1 ∧
      (referenceData γ b d z).fullWeight i - 1 < 1/10 at h
    constructor <;> linarith
  · intro j
    have h := abs_lt.mp ((q.2.2.2.1 j).trans_lt (dev.trans_lt small))
    change -(1/10) < (referenceData γ b d z).boundaryWeight j - realizationCriticalParameter 0 ∧
      (referenceData γ b d z).boundaryWeight j - realizationCriticalParameter 0 < 1/10 at h
    have h0 := realizationCriticalParameter_ge_half (by norm_num : (0:ℝ) ≤ 1/2)
    have hs : realizationCriticalParameter 0 ^ 2 = (1-0)/2 := Real.sq_sqrt (by norm_num)
    constructor <;> nlinarith

/-- The logarithmic scales at different forces are comparable. -/
theorem reference_log :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      |Real.log (waist γ b (branchRadius γ b) d F)| ≤ 2*|Real.log (referenceWaist γ b d)| := by
  obtain ⟨C,hC,R⟩ := referenceWaist_ratio γ b
  obtain ⟨_,_,W⟩ := referenceData_window γ b
  have gp := half_pos (doublingSourceGamma_pos γ b)
  have h0 : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hs : Tendsto (fun d : ℝ => C*d*d) (𝓝[>] 0) (𝓝 0) := by
    simpa using (h0.const_mul C).mul h0
  filter_upwards [R,W,hs.eventually_lt_const gp,self_mem_nhdsWithin] with d r w small hd F hF
  change 0 < d at hd
  have h1 := (r F hF).1
  have e : Real.log (referenceWaist γ b d) =
      doublingVarsigma (input γ b (branchRadius γ b) d 0) / d := Real.log_exp _
  have h2 : C*d ≤ |Real.log (referenceWaist γ b d)| := by
    rw [e,abs_div,abs_of_pos hd,le_div_iff₀ hd]
    exact small.le.trans (by linarith [w.1,neg_abs_le (doublingVarsigma (input γ b (branchRadius γ b) d 0))])
  unfold waist at h1 ⊢
  rw [Real.log_div (finiteDoublingWaistScale_pos _ _).ne' (referenceWaist_pos γ b d).ne'] at h1
  linarith [abs_sub_abs_le_abs_sub
    (Real.log (finiteDoublingWaistScale (doublingVarsigma (input γ b (branchRadius γ b) d F)) d))
    (Real.log (referenceWaist γ b d)),h1,h2]

end SteklovLean.Realization.Finite.ForceBallField
