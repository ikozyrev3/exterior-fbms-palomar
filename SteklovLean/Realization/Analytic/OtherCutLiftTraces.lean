module

public import SteklovLean.Realization.Analytic.ArticleDoublingMixedCentreSeparation
public import SteklovLean.Realization.Analytic.FilledCorrectionReceivingHalfTraces
public import SteklovLean.Realization.Analytic.FullLiftHeightNormDoubling
public import SteklovLean.Realization.Analytic.FullLiftOwnTrace
public import SteklovLean.Realization.Analytic.ReceivingCircleLiftTraceIdentity
public import SteklovLean.Realization.Analytic.ReceivingPhysicalStripPatch

@[expose] public section

/-! For lem:lift, doubling: the traces at the other cuts of the canonical lift from one cut, half or full. The value
is `O*(R)‖f‖` in `C^{2,α}` and the scaled conormal derivative is `O*(R)‖f‖` in `C^{1,α}`. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory Interface
local instance localInstance_7deb9e7d_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

section
variable {d δ R L : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d ≤ 1 / 2)
  (t : Ici (filledDoublingA d)) (θ0 : ℝ) (hR : 0 < R) (hR1 : R ≤ 1) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
  (hδ : 0 < δ) (hδ1 : δ < 1) (f : CircleMeanZeroC2Jet α) (q : CompactFourSource α)
  (hq : halfBoundaryResidualSourceSpec hd0.le hd t θ0 hR hα hα1 f q.val)
  (z : ℝ × FilledC2HolderJet (filledDoublingA d) α)
  (hz : filledPeriodizedCorrectionSpec (δ := δ) hd0 hd hα1 t θ0 q z)

include hq hz hR1 hδ hδ1 in
/-- The global pointwise bound of the correction, from its specification only. -/
theorem correction_global_value_bound (p : FilledCylinder (filledDoublingA d)) :
    |filledWeightedEndValue δ z.1 z.2 p| ≤ holeGlobalCorrectionValueBound α d t.val p.1.val R ‖f‖ := by
  have hint : Integrable (fun w : ℂ => |values q.val w|) volume := by
    simpa only [Real.norm_eq_abs] using
      ((values q.val).continuous.integrable_of_hasCompactSupport hq.2.2.2.2.1).norm
  have hmass := holeResidual_end_mass_le hd0.le hd t θ0 hR hR1 hα hα1 f.val
    (circleMeanZeroC2Jet_integral_zero f) _ hq.1 hq.2.2.2.2.2.2.1 hq.2.2.1
  exact filledPeriodizedCorrection_global_value_bound hd0 hd hδ hδ1 hα hα1 t θ0 q.val hint hR
    (holeResidualSharpCompactConstant_nonneg hα) (norm_nonneg f) hq.2.2.2.2.2.2.1 q.property hq.2.2.1 hmass
    (filledPeriodizedForcingCLM (δ := δ) hd0.le hd hα1.le t θ0 q)
    (filledPeriodizedForcingCLM_values hd0.le hd hα1.le t θ0 q) z.2 (fun p _ => hz.1 p) hz.2.1 p

include hq hz hR1 in
/-- **Traces at another full cut.** The source may be half or full. -/
theorem correction_full_receiving_traces (ht : t.val ≤ filledDoublingT d + L) (t1 : Ici (filledDoublingA d))
    (θ1 : ℝ) (hfull1 : 4 ≤ filledDoublingScale d t1.val * (t1.val - filledDoublingA d)) {S b : ℝ} (hS : 0 < S)
    (hSR : S ≤ R) (hb : t1.val + 2 ≤ b) :
    ∃ (V : CircleC2Jet α) (W : CircleC1Jet α),
      ‖V‖ + ‖W‖ ≤ receivingValueConormalTraceFactor *
        (512 * holeGlobalNativeStripPatchBound α δ L d t.val b R ‖f‖) ∧
      (2 + filledDoublingScale d t.val * (S / filledDoublingScale d t1.val) < filledDoublingScale d t.val *
          dist (t1.val, (θ1 : AddCircle (2 * Real.pi))) (t.val, (θ0 : AddCircle (2 * Real.pi))) →
        ∀ θ : AddCircle (2 * Real.pi),
          filledPeriodizedHomogeneousSeed hd hα1.le hδ.le hδ1.le t θ0 R f.val z.1 z.2
            (filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val, θ1) θ S) = V.val.1 θ ∧
          filledPhysicalCutScaledConormalTrace d (filledDoublingScale d t1.val) (t1.val, θ1) θ S
            (filledPeriodizedHomogeneousSeed hd hα1.le hδ.le hδ1.le t θ0 R f.val z.1 z.2) = values W.val.1 θ) := by
  have hk1 := filledDoublingScale_pos hd0.le hd t1.property
  have hklo := filledDoublingScale_ge_half hd0.le hd t1.property
  have hS1 := hSR.trans hR1
  have hinterior := full_circle_interior hd0.le hd t1 θ1 hfull1 hS.le hS1
  let Z : Set (filledDoublingComplexEndDomain d (filledDoublingScale d t1.val) (t1.val, θ1)) := {w | ‖w.val‖ ≤ 1}
  have hcircle : ∀ θ, holePolarPoint S 1 θ ∈
      filledDoublingComplexEndDomain d (filledDoublingScale d t1.val) (t1.val, θ1) := fun θ => (hinterior θ).le
  have hCZ : ∀ θ, (⟨holePolarPoint S 1 θ, hcircle θ⟩ :
      filledDoublingComplexEndDomain d (filledDoublingScale d t1.val) (t1.val, θ1)) ∈ Z := by
    intro θ
    change ‖holePolarPoint S 1 θ‖ ≤ 1
    rw [holePolarPoint_norm hS.le zero_le_one θ, mul_one]; exact hS1
  have hZb : ∀ w ∈ Z,
      (filledDoublingPhysicalEndCylinderMap d (filledDoublingScale d t1.val) (t1.val, θ1) w).1.val ≤ b := by
    intro w hw
    change t1.val + w.val.re / filledDoublingScale d t1.val ≤ b
    have h1 : w.val.re ≤ 1 := (Complex.re_le_norm _).trans hw
    have h2 : w.val.re / filledDoublingScale d t1.val ≤ 2 := by rw [div_le_iff₀ hk1]; linarith
    linarith
  have hpatch := filledPhysicalScaledPatchC2Norm_of_global_strip hk1 hklo hS hSR hα1.le (t1.val, θ1) Z
    (filledNativeCorrectionC2Jet hd0.le hd hα1.le hδ.le hδ1.le z.1 z.2) hZb
    (B := holeGlobalNativeStripPatchBound α δ L d t.val b R ‖f‖) (fun D hD h hh hhR =>
      filledPeriodizedCorrection_global_native_strip_C2_bound hd0 hd hδ hδ1 hα hα1 t θ0 f.val hR hR1 ht q.val
        q.property (filledPeriodizedForcingCLM (δ := δ) hd0.le hd hα1.le t θ0 q)
        (filledPeriodizedForcingCLM_values hd0.le hd hα1.le t θ0 q) z.2 hz.2.2.2 hq.2.2.2.2.2.1
        (correction_global_value_bound hd0 hd t θ0 hR hR1 hα hα1 hδ hδ1 f q hq z hz) D hD hh hhR)
  refine ⟨receivingNativeCircleValueJet hd0.le hd hα1.le hδ.le hδ1.le t1 θ1 z.1 z.2 hS.le Z hcircle hCZ hinterior,
    receivingNativeCircleConormalJet hd0.le hd hα1.le hδ.le hδ1.le t1 θ1 z.1 z.2 hS.le hS1 Z hcircle hCZ hinterior,
    (receivingNativeCircleJets_pair_norm_le hd0.le hd hα1.le hδ.le hδ1.le t1 θ1 z.1 z.2 hS.le hS1 Z hcircle hCZ
      hinterior).trans (mul_le_mul_of_nonneg_left hpatch receivingValueConormalTraceFactor_pos.le), fun hsep θ => ?_⟩
  have h := receivingNativeCircleJets_same_lift_of_separation (R := R) hd0.le hd hα1.le hδ.le hδ1.le t t1 θ0 θ1 f.val z.1 z.2
    hS hS1 Z hcircle hCZ hinterior hsep θ
  refine ⟨?_, h.2.symm⟩
  have h1 := filledHomogeneousQuotient_real hd0.le hd hα1.le hδ.le hδ1.le t
    ⟨(filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val, θ1) θ S).1, (hinterior θ).le⟩ θ0 R
    (filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val, θ1) θ S).2 f.val z.1 z.2
  exact h1.symm.trans h.1.symm

include hq hz hR1 in
/-- **Traces at another half cut.** The source may be half or full. -/
theorem correction_half_receiving_traces (ht : t.val ≤ filledDoublingT d + L) (t1 : Ici (filledDoublingA d))
    (hcentre1 : t1.val = filledDoublingA d) (θ1 : ℝ) {S : ℝ} (hS : 0 < S) (hSR : S ≤ R) :
    ∃ (V : HalfIntervalC2Jet α) (W : HalfIntervalC1Jet α),
      ‖V‖ + ‖W‖ ≤ receivingValueConormalTraceFactor *
        (1024 * holeGlobalNativeStripPatchBound α δ L d t.val (filledDoublingA d + 2) R ‖f‖) ∧
      (2 + filledDoublingScale d t.val * (S / filledDoublingScale d t1.val) < filledDoublingScale d t.val *
          dist (t1.val, (θ1 : AddCircle (2 * Real.pi))) (t.val, (θ0 : AddCircle (2 * Real.pi))) →
        ∀ x : NeckHalfAngle,
          filledPeriodizedHomogeneousSeed hd hα1.le hδ.le hδ1.le t θ0 R f.val z.1 z.2
            (filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val, θ1)
              (x.val : AddCircle (2 * Real.pi)) S) = V.val.1 x ∧
          filledPhysicalCutScaledConormalTrace d (filledDoublingScale d t1.val) (t1.val, θ1)
            (x.val : AddCircle (2 * Real.pi)) S
            (filledPeriodizedHomogeneousSeed hd hα1.le hδ.le hδ1.le t θ0 R f.val z.1 z.2) = W.val.1 x) := by
  have h := filledPeriodizedCorrection_receiving_half_trace_bound hd0 hd hδ hδ1 hα hα1 t θ0 f.val hR hR1 ht q.val
    q.property (filledPeriodizedForcingCLM (δ := δ) hd0.le hd hα1.le t θ0 q)
    (filledPeriodizedForcingCLM_values hd0.le hd hα1.le t θ0 q) z.2 hz.2.2.2 hq.2.2.2.2.2.1
    (correction_global_value_bound hd0 hd t θ0 hR hR1 hα hα1 hδ hδ1 f q hq z hz) hz.2.1 t1 hcentre1 θ1 S hS hSR ‖f‖
    le_rfl
  unfold receivingHalfTraceConclusion at h
  obtain ⟨h1, _, h3⟩ := h
  refine ⟨_, _, h1, fun hsep x => ?_⟩
  have h4 := h3 hsep x
  refine ⟨?_, h4.2.symm⟩
  have hk1 := filledDoublingScale_pos hd0.le hd t1.property
  have h5 := filledHomogeneousQuotient_real hd0.le hd hα1.le hδ.le hδ1.le t
    ⟨(filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val, θ1) (x.val : AddCircle (2 * Real.pi)) S).1,
      holePolarPoint_half_mem_end hk1 hS.le (t1.val, θ1) hcentre1 x⟩ θ0 R
    (filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val, θ1) (x.val : AddCircle (2 * Real.pi)) S).2
    f.val z.1 z.2
  exact h5.symm.trans h4.1.symm

end

/-- The receiving bound is `O*(R)`: at most `B R (1 + |log R|)^44 N` when `1/|d| ≤ C (1 + |log R|)`. -/
theorem receiving_trace_bound_rate {α : ℝ≥0} (hα : 0 < (α : ℝ)) {δ L C : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hL : 0 ≤ L) (hC : 1 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {d t b R N : ℝ}, FilledPole d → d ≤ 1 / 2 → filledDoublingA d ≤ t → t ≤ filledDoublingT d + L →
      b ∈ Icc (filledDoublingA d + 1) (filledDoublingT d + L + 2) → 0 < R →
      1 / |d| ≤ C * (1 + |Real.log R|) → 0 ≤ N →
      receivingValueConormalTraceFactor * (1024 * |holeGlobalNativeStripPatchBound α δ L d t b R N|) ≤
        B * R * (1 + |Real.log R|) ^ 44 * N := by
  have hF := receivingValueConormalTraceFactor_pos
  set P := |8 * stripRatePolynomialConstant α δ L * (10 * C + L + 4) * C ^ 41| with hP
  refine ⟨receivingValueConormalTraceFactor * 1024 * P, by positivity, ?_⟩
  intro d t b R N hd0 hd ht0 ht hb hR hdY hN
  have hY : 1 ≤ 1 + |Real.log R| := le_add_of_nonneg_right (abs_nonneg _)
  have h1 := abs_holeGlobalNativeStripPatchBound_le_log_rate α δ L d t b R N hR.le
  have h2 := gradient_constant_le_full hα hδ hδ1 hL hC hd0 hd hY hdY hN ht0 ht hb
  have h3 := holeGlobalNativeStripLogRateConstant_nonneg α δ L d t b N
  have h4 : 8 * stripRatePolynomialConstant α δ L * (10 * C + L + 4) * C ^ 41 * (1 + |Real.log R|) ^ 44 * N ≤
      P * (1 + |Real.log R|) ^ 44 * N := by
    gcongr
    exact le_abs_self _
  have h5 : holeGlobalNativeStripLogRateConstant α δ L d t b N * (1 + |Real.log R|) ^ 2 ≤
      P * (1 + |Real.log R|) ^ 44 * N := by
    have h6 : 0 ≤ holeGlobalNativeStripLogRateConstant α δ L d t b N * (1 + |Real.log R|) ^ 2 := by positivity
    linarith
  calc receivingValueConormalTraceFactor * (1024 * |holeGlobalNativeStripPatchBound α δ L d t b R N|)
      ≤ receivingValueConormalTraceFactor * (1024 *
        (holeGlobalNativeStripLogRateConstant α δ L d t b N * R * (1 + |Real.log R|) ^ 2)) := by gcongr
    _ = receivingValueConormalTraceFactor * 1024 * R *
        (holeGlobalNativeStripLogRateConstant α δ L d t b N * (1 + |Real.log R|) ^ 2) := by ring
    _ ≤ receivingValueConormalTraceFactor * 1024 * R * (P * (1 + |Real.log R|) ^ 44 * N) := by gcongr
    _ = _ := by ring

/-- On the whole circle of radius `S` around the full centre `(t₁, θ₁)`, the value and the scaled conormal derivative
of `u` are `C^{2,α}` and `C^{1,α}` functions with norms at most `M` in total. -/
def FullCutTraceBound (α : ℝ≥0) (d t1 θ1 S : ℝ) (u : ℝ × ℝ → ℝ) (M : ℝ) : Prop :=
  ∃ (V : CircleC2Jet α) (W : CircleC1Jet α), ‖V‖ + ‖W‖ ≤ M ∧ ∀ θ : AddCircle (2 * Real.pi),
    u (filledPhysicalRadialCurve (filledDoublingScale d t1) (t1, θ1) θ S) = V.val.1 θ ∧
    filledPhysicalCutScaledConormalTrace d (filledDoublingScale d t1) (t1, θ1) θ S u = values W.val.1 θ

/-- The same on the half circle around the half centre `(t₁, θ₁)`, `t₁ = a`. -/
def HalfCutTraceBound (α : ℝ≥0) (d t1 θ1 S : ℝ) (u : ℝ × ℝ → ℝ) (M : ℝ) : Prop :=
  ∃ (V : HalfIntervalC2Jet α) (W : HalfIntervalC1Jet α), ‖V‖ + ‖W‖ ≤ M ∧ ∀ x : NeckHalfAngle,
    u (filledPhysicalRadialCurve (filledDoublingScale d t1) (t1, θ1) (x.val : AddCircle (2 * Real.pi)) S) =
      V.val.1 x ∧
    filledPhysicalCutScaledConormalTrace d (filledDoublingScale d t1) (t1, θ1) (x.val : AddCircle (2 * Real.pi)) S u =
      W.val.1 x

/-- **The traces at the other cuts of the doubling** (lem:lift: the first terms are zero at all the other cuts).
Assumes the finite-doubling data for the offsets and the angles of the full centres, proved for the balanced data in `Analytic.DoublingInstance`. For all small `d`,
with `R = (5/2)√τ(d)`: the lift from a full cut has traces `O*(R)‖f‖` at every other full cut and at every half cut, and
the lift from a half cut has traces `O*(R)‖f‖` at every full cut. The angles of the half centres are arbitrary here. -/
theorem doubling_lift_other_cut_traces {γ β : ℕ} (offsets : ExactDoublingCentreOffsets (Fin γ))
    (angles : ExactDoublingFullCentreAngles γ) (halfAngle : ℝ → Fin β → AddCircle (2 * Real.pi)) {α : ℝ≥0}
    (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ d : ℝ in nhdsWithin 0 (Ioi 0), ∃ (hd0 : 0 < d) (hd : d ≤ 1 / 2)
      (hR : 0 < articleDoublingCutRadius offsets d) (hR1 : articleDoublingCutRadius offsets d ≤ 1),
      (∀ (i : Fin γ) (t : Ici (filledDoublingA d)), t.val = filledDoublingT d + offsets.shift d i →
        ∃ hfull : 4 ≤ filledDoublingScale d t.val * (t.val - filledDoublingA d),
        ∀ θ0 : ℝ, (θ0 : AddCircle (2 * Real.pi)) = angles.angle d i → ∀ f : CircleMeanZeroC2Jet α,
          (∀ j : Fin γ, i ≠ j → ∀ θ1 : ℝ, (θ1 : AddCircle (2 * Real.pi)) = angles.angle d j →
            FullCutTraceBound α d (filledDoublingT d + offsets.shift d j) θ1 (articleDoublingCutRadius offsets d)
              (fullBoundaryLiftValue hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f)
              (B * articleDoublingCutRadius offsets d *
                (1 + |Real.log (articleDoublingCutRadius offsets d)|) ^ 44 * ‖f‖)) ∧
          (∀ (j : Fin β) (θ1 : ℝ), (θ1 : AddCircle (2 * Real.pi)) = halfAngle d j →
            HalfCutTraceBound α d (filledDoublingA d) θ1 (articleDoublingCutRadius offsets d)
              (fullBoundaryLiftValue hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f)
              (B * articleDoublingCutRadius offsets d *
                (1 + |Real.log (articleDoublingCutRadius offsets d)|) ^ 44 * ‖f‖))) ∧
      ∀ (j : Fin β) (t : Ici (filledDoublingA d)) (hcentre : t.val = filledDoublingA d) (θ0 : ℝ),
        (θ0 : AddCircle (2 * Real.pi)) = halfAngle d j → ∀ f : CircleMeanZeroC2Jet α,
        ∀ (i : Fin γ) (θ1 : ℝ), (θ1 : AddCircle (2 * Real.pi)) = angles.angle d i →
          FullCutTraceBound α d (filledDoublingT d + offsets.shift d i) θ1 (articleDoublingCutRadius offsets d)
            (halfBoundaryLiftValue hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f)
            (B * articleDoublingCutRadius offsets d *
              (1 + |Real.log (articleDoublingCutRadius offsets d)|) ^ 44 * ‖f‖) := by
  have hC0 : 0 ≤ 2 / offsets.coupling := (div_pos two_pos offsets.coupling_pos).le
  have hrate := receiving_trace_bound_rate (L := 1) hα hδ hδ1 zero_le_one
    (le_max_left 1 (2 * (2 / offsets.coupling) * (1 + |Real.log (5 / 2)|)))
  obtain ⟨B, hB, hrate⟩ := hrate
  refine ⟨B, hB, ?_⟩
  filter_upwards [exact_doubling_inverse_parameter_le_log_waist offsets, offsets.waistScale_pos,
    exact_doubling_cut_radius_eventually_lt offsets one_pos, exact_doubling_centres_eventually_unit_bounded offsets,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num),
    exact_doubling_full_centres_eventually_correction_support_separated offsets angles,
    exact_doubling_full_to_half_eventually_correction_support_separated offsets angles halfAngle,
    exact_doubling_half_to_full_eventually_correction_support_separated offsets angles halfAngle]
    with d hpole hτ hsmall hshift hd hsepFF hsepFH hsepHF
  have hR : 0 < articleDoublingCutRadius offsets d := realizationArticleCutRadius_pos hτ
  have hR1 : articleDoublingCutRadius offsets d ≤ 1 := by linarith
  have hdY : 1 / |d| ≤ max 1 (2 * (2 / offsets.coupling) * (1 + |Real.log (5 / 2)|)) *
      (1 + |Real.log (articleDoublingCutRadius offsets d)|) := by
    rw [abs_of_pos hd.1]
    rw [one_div] at hpole ⊢
    exact (article_pole_le_cut_log hτ hC0 hpole).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hcen (i : Fin γ) := full_centre_far hd.1 hd.2.le (hshift i)
  have hup (i : Fin γ) : filledDoublingT d + offsets.shift d i ≤ filledDoublingT d + 1 := by
    linarith [(abs_le.mp (hshift i)).2]
  have hAT : filledDoublingA d ≤ filledDoublingT d := by
    have : 0 ≤ Real.log (1 / d) := Real.log_nonneg (by rw [le_div_iff₀ hd.1]; linarith [hd.2])
    unfold filledDoublingT; linarith
  have hboundF {t : ℝ} (h1 : filledDoublingA d ≤ t) (h2 : t ≤ filledDoublingT d + 1) (f : CircleMeanZeroC2Jet α) :
      receivingValueConormalTraceFactor * (512 * holeGlobalNativeStripPatchBound α δ 1 d t (filledDoublingT d + 1 + 2)
        (articleDoublingCutRadius offsets d) ‖f‖) ≤ B * articleDoublingCutRadius offsets d *
          (1 + |Real.log (articleDoublingCutRadius offsets d)|) ^ 44 * ‖f‖ := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ receivingValueConormalTraceFactor_pos.le)
      (hrate hd.1 hd.2.le h1 h2 ⟨by linarith, le_rfl⟩ hR hdY (norm_nonneg f))
    linarith [le_abs_self (holeGlobalNativeStripPatchBound α δ 1 d t (filledDoublingT d + 1 + 2)
      (articleDoublingCutRadius offsets d) ‖f‖), abs_nonneg (holeGlobalNativeStripPatchBound α δ 1 d t
        (filledDoublingT d + 1 + 2) (articleDoublingCutRadius offsets d) ‖f‖)]
  refine ⟨hd.1, hd.2.le, hR, hR1, fun i t ht => ?_, fun j t hcentre θ0 hθ0 f i θ1 hθ1 => ?_⟩
  · have hfar := (hcen i).2
    rw [← ht] at hfar
    have htT : t.val ≤ filledDoublingT d + 1 := by rw [ht]; exact hup i
    refine ⟨hfar, fun θ0 hθ0 f => ⟨fun j hij θ1 hθ1 => ?_, fun j θ1 hθ1 => ?_⟩⟩
    · have h := correction_full_receiving_traces hd.1 hd.2.le t θ0 hR hR1 hα hα1 hδ hδ1 f _
        (fullBoundaryResidualCLM_spec hd.1.le hd.2.le t θ0 hfar hR hR1 hα hα1 f) _
        (fullBoundaryCorrectionCLM_spec hd.1 hd.2.le t θ0 hfar hR hR1 hα hα1 hδ hδ1 f) htT
        ⟨filledDoublingT d + offsets.shift d j, (hcen j).1⟩ θ1 (hcen j).2 hR le_rfl
        (b := filledDoublingT d + 1 + 2) (by linarith [hup j])
      obtain ⟨V, W, hVW, h⟩ := h
      refine ⟨V, W, hVW.trans (hboundF t.property htT f), h ?_⟩
      have hs := hsepFF i j hij _ hR.le le_rfl
      rw [← ht, ← hθ0, ← hθ1, div_mul_eq_mul_div, mul_div_assoc] at hs
      exact hs
    · have h := correction_half_receiving_traces hd.1 hd.2.le t θ0 hR hR1 hα hα1 hδ hδ1 f _
        (fullBoundaryResidualCLM_spec hd.1.le hd.2.le t θ0 hfar hR hR1 hα hα1 f) _
        (fullBoundaryCorrectionCLM_spec hd.1 hd.2.le t θ0 hfar hR hR1 hα hα1 hδ hδ1 f) htT
        ⟨filledDoublingA d, le_refl (filledDoublingA d)⟩ rfl θ1 hR le_rfl
      obtain ⟨V, W, hVW, h⟩ := h
      refine ⟨V, W, hVW.trans (le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_abs_self _)
        (by norm_num)) receivingValueConormalTraceFactor_pos.le)
        (hrate hd.1 hd.2.le t.property htT ⟨by linarith, by linarith⟩ hR hdY (norm_nonneg f))), h ?_⟩
      have hs := hsepFH i j _ hR.le le_rfl
      rw [← ht, ← hθ0, ← hθ1, div_mul_eq_mul_div, mul_div_assoc] at hs
      exact hs
  · have htT : t.val ≤ filledDoublingT d + 1 := by rw [hcentre]; linarith
    have h := correction_full_receiving_traces hd.1 hd.2.le t θ0 hR hR1 hα hα1 hδ hδ1 f _
      (halfBoundaryResidualCLM_spec hd.1.le hd.2.le t θ0 hcentre hR hR1 hα hα1 f) _
      (halfBoundaryCorrectionCLM_spec hd.1 hd.2.le t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f) htT
      ⟨filledDoublingT d + offsets.shift d i, (hcen i).1⟩ θ1 (hcen i).2 hR le_rfl
      (b := filledDoublingT d + 1 + 2) (by linarith [hup i])
    obtain ⟨V, W, hVW, h⟩ := h
    refine ⟨V, W, hVW.trans (hboundF t.property htT f), h ?_⟩
    have hs := hsepHF i j _ hR.le le_rfl
    rw [← hcentre, ← hθ0, ← hθ1, div_mul_eq_mul_div, mul_div_assoc] at hs
    exact hs


end Steklov.Realization.Analytic
