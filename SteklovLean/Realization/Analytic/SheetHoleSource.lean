module

public import SteklovLean.Realization.Analytic.HalfCutNeumannTraces
public import SteklovLean.Realization.Analytic.LogPoleRadiusDifferenceBound

@[expose] public section

/-! For lem:sheet, particular solutions. A source which is `O(M/r²)` near one half hole of radius `R`, extended into the hole
with size `M/R²`, satisfies the bounds used in lem:lift for data of norm `N = const·M/R`: its total mass is
`O(M(1+|log R|))`. Hence the solution on the filled sheet has traces `O(M(1+|log R|)^n)` on the own cut. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_71459bc1_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩


/-- The size of the data in lem:lift whose residual dominates the source. -/
def holeSourceDataNorm (α : ℝ≥0) (R M : ℝ) : ℝ := M / (holeGlobalMetricResidualConstant α * R)

theorem holeGlobalMetricResidualConstant_pos {α : ℝ≥0} (hα : 0 < (α : ℝ)) : 0 < holeGlobalMetricResidualConstant α := by
  refine lt_of_le_of_ne (holeGlobalMetricResidualConstant_nonneg hα) fun h => ?_
  have := holeResidualSharpCompactConstant_pos hα
  unfold holeResidualSharpCompactConstant at this
  rw [← h, mul_zero] at this
  exact lt_irrefl _ this

theorem exists_circleJet_norm (α : ℝ≥0) {N : ℝ} (hN : 0 ≤ N) : ∃ f : CircleC2Jet α, ‖f‖ = N := by
  have hne : circleC2ConstantJet α 1 ≠ 0 := fun h => by
    have h1 := circleC2ConstantJet_value α 1 0
    rw [h] at h1
    exact zero_ne_one h1
  refine ⟨(N / ‖circleC2ConstantJet α 1‖) • circleC2ConstantJet α 1, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hne)]

section
variable {α : ℝ≥0} {R M : ℝ} {q : CompactFourSource α}


end

theorem trace_scalar_bound {A R e n v w B : ℝ} (hA : 0 ≤ A) (hR1 : R ≤ 1) (hv : 0 ≤ v) (hw : 0 ≤ w) (he : e ≤ v)
    (hn : n ≤ (A * R + 1) * w) (hB : v + w ≤ B) : e + n ≤ (A + 1) * B := by
  have h1 : A * R * w ≤ A * w := by nlinarith [mul_nonneg hA hw]
  have h2 := mul_le_mul_of_nonneg_left hB hA
  have h3 := mul_nonneg hA hv
  linarith

theorem halfCut_traces_of_jets {α : ℝ≥0} {d t1 θ1 S M : ℝ} {u : ℝ × ℝ → ℝ} {V : HalfIntervalC2Jet α}
    {W : HalfIntervalC1Jet α} (hV : V ∈ halfNeumannC2Submodule α)
    (h1 : ∀ x : NeckHalfAngle,
      u (filledPhysicalRadialCurve (filledDoublingScale d t1) (t1, θ1) (x.val : AddCircle (2 * Real.pi)) S) = V.val.1 x)
    (h2 : ∀ x : NeckHalfAngle,
      filledPhysicalCutScaledConormalTrace d (filledDoublingScale d t1) (t1, θ1) (x.val : AddCircle (2 * Real.pi)) S u =
        -W.val.1 x) (hM : ‖V‖ + ‖W‖ ≤ M) :
    HalfCutNeumannTraces α d t1 θ1 S u (fun _ => 0) (fun _ => 0) M :=
  ⟨V, -W, hV, by rw [norm_neg]; exact hM, fun x => ⟨(h1 x).trans (zero_add _).symm, (h2 x).trans (zero_add _).symm⟩⟩

section
variable {d δ R : ℝ} {α : ℝ≥0} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1)
  (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α)
  (hRobin : ∀ θ, filledWeightedEndRobin (filledDoublingC d) δ C U θ = 0) (t : Ici (filledDoublingA d)) (θ0 : ℝ)
  (hk : 0 < filledDoublingScale d t.val) (hklo : 1 / 2 ≤ filledDoublingScale d t.val) (hR : 0 < R) (hR1 : R ≤ 1)

theorem correction_value_neumann :
    halfCircleC2RestrictionCLM α
      (filledNativeBoundaryCircleValueJet hd0 hd hα hα1 hδ hδ1 C U hRobin hk hklo hR.le hR1 θ0) ∈ halfNeumannC2Submodule α := by
  refine halfCircleC2Restriction_mem_neumann _ fun right => ?_
  exact filledBoundaryCircleValueJet_endpoint_first_zero hk hklo hR.le hR1 θ0 hα hα1 _ _ right

theorem correction_value_reading (hcentre : t.val = filledDoublingA d) (x : NeckHalfAngle) :
    filledNativeOmegaCorrection hd hα1 hδ hδ1 C U
      (filledPhysicalRadialCurve (filledDoublingScale d t.val) (t.val, θ0) (x.val : AddCircle (2 * Real.pi)) R) =
    (halfCircleC2RestrictionCLM α
      (filledNativeBoundaryCircleValueJet hd0 hd hα hα1 hδ hδ1 C U hRobin hk hklo hR.le hR1 θ0)).val.1 x := by
  have h1 := filledNativeBoundaryCircleValueJet_reading hd0 hd hα hα1 hδ hδ1 C U hRobin hk hklo hR.le hR1 θ0
    (x.val : AddCircle (2 * Real.pi)) (by rw [circleFirstCosine_real]; exact Real.cos_nonneg_of_mem_Icc x.property)
  have h2 : filledPhysicalRadialCurve (filledDoublingScale d t.val) (t.val, θ0) (x.val : AddCircle (2 * Real.pi)) R =
      filledPhysicalRadialCurve (filledDoublingScale d t.val) (filledDoublingA d, θ0) (x.val : AddCircle (2 * Real.pi)) R :=
    congrArg (fun s : ℝ => filledPhysicalRadialCurve (filledDoublingScale d t.val) (s, θ0) (x.val : AddCircle (2 * Real.pi)) R)
      hcentre
  rw [h2]
  exact h1.symm

theorem correction_conormal_reading (hcentre : t.val = filledDoublingA d) (x : NeckHalfAngle) :
    filledPhysicalCutScaledConormalTrace d (filledDoublingScale d t.val) (t.val, θ0) (x.val : AddCircle (2 * Real.pi)) R
      (filledNativeOmegaCorrection hd hα1 hδ hδ1 C U) =
    -(receivingNativeHalfConormalJet hd0 hd hα hα1 hδ hδ1 C U hRobin t θ0 hR.le hR1).val.1 x := by
  have hcos : 0 ≤ circleCosine (2 * Real.pi) 1 (x.val : AddCircle (2 * Real.pi)) := by
    rw [circleFirstCosine_real]
    exact Real.cos_nonneg_of_mem_Icc x.property
  have h1 := receivingNativeHalfConormalJet_factor hd0 hd hα hα1 hδ hδ1 C U hRobin t θ0 hR.le hR1 x
  have h2 := filledNativeBoundaryCircleNormalJet_actual_deriv hd0 hd hα hα1 hδ hδ1 C U hRobin t hcentre θ0
    hR hR1 (x.val : AddCircle (2 * Real.pi)) hcos
  have hdf : DifferentiableAt ℝ
      (filledNativeCorrectionRadialTrace hd hα1 hδ hδ1 t θ0 C U (x.val : AddCircle (2 * Real.pi))) R :=
    (filledBoundaryNativeRadial_hasDerivAt hd0 hd hα hα1 hδ hδ1 C U hRobin t hcentre θ0 hR
      (x.val : AddCircle (2 * Real.pi)) hcos).differentiableAt
  have h3 : derivWithin (fun r => filledNativeOmegaCorrection hd hα1 hδ hδ1 C U
      (filledPhysicalRadialCurve (filledDoublingScale d t.val) (t.val, θ0) (x.val : AddCircle (2 * Real.pi)) r)) (Ici R) R =
      deriv (filledNativeCorrectionRadialTrace hd hα1 hδ hδ1 t θ0 C U (x.val : AddCircle (2 * Real.pi))) R :=
    hdf.derivWithin (uniqueDiffOn_Ici R R self_mem_Ici)
  unfold filledPhysicalCutScaledConormalTrace
  rw [h3, h1, h2]
  ring

/-- The traces of a solution on the filled sheet on a half cut around a boundary centre. -/
theorem correction_halfCut_traces (hcentre : t.val = filledDoublingA d) {B : ℝ}
    (hB : ‖filledNativeBoundaryCircleValueJet hd0 hd hα hα1 hδ hδ1 C U hRobin hk hklo hR.le hR1 θ0‖ +
      ‖filledNativeBoundaryCircleNormalJet hd0 hd hα hα1 hδ hδ1 C U hRobin hk hklo hR.le hR1 θ0‖ ≤ B) :
    HalfCutNeumannTraces α d t.val θ0 R (filledNativeOmegaCorrection hd hα1 hδ hδ1 C U) (fun _ => 0) (fun _ => 0)
      ((256 * (1 + 2 * Real.exp 2) + 1) * B) := by
  exact halfCut_traces_of_jets (correction_value_neumann hd0 hd hα hα1 hδ hδ1 C U hRobin t θ0 hk hklo hR hR1)
    (correction_value_reading hd0 hd hα hα1 hδ hδ1 C U hRobin t θ0 hk hklo hR hR1 hcentre)
    (correction_conormal_reading hd0 hd hα hα1 hδ hδ1 C U hRobin t θ0 hR hR1 hcentre)
    (trace_scalar_bound (by positivity) hR1 (norm_nonneg _) (norm_nonneg _) (norm_halfCircleC2RestrictionCLM_apply_le α _)
      (receivingNativeHalfConormalJet_norm_le hd0 hd hα hα1 hδ hδ1 C U hRobin t θ0 hR.le hR1) hB)

end

/-- The solution on the filled sheet for a source near the half centre `(a, θ₀)`. -/
def holeSourceField {d δ : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (hδ : 0 < δ) (hδ1 : δ < 1) (t : Ici (filledDoublingA d)) (θ0 : ℝ) (q : CompactFourSource α) : ℝ × ℝ → ℝ :=
  let z := filledPeriodizedCorrectionCLM hd0 hd hα hα1 hδ hδ1 t θ0 q
  filledNativeOmegaCorrection hd hα1.le hδ.le hδ1.le z.1 z.2


end Steklov.Realization.Analytic
