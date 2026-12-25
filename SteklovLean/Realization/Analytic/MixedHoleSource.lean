module

public import SteklovLean.Realization.Analytic.FullCutJetTraces
public import SteklovLean.Realization.Analytic.HalfSheetSuperposition
public import SteklovLean.Realization.Analytic.SheetFarSource

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! For lem:sheet, particular solutions on a sheet with full and half holes: the solution for a source `O(M/r²)` near one hole,
full or half, has traces `O(M(1+|log R|)^44)` on every full cut and on every half cut. -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory Filter
local instance localInstance_b6d4224a_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- `IsHalfHoleSource` with the half plane replaced by the domain `S` of the scaled coordinate at the centre: a normalized
source of size `M` near a hole of radius `R`, cut off and extended into the hole. -/
structure IsHoleSource {α : ℝ≥0} (S : Set ℂ) (R M : ℝ) (q : CompactFourSource α) : Prop where
  decay : ∀ z ∈ S, R ≤ ‖z‖ → |values q.val z| ≤ M / ‖z‖ ^ 2
  scaled : sourceScaledHolderNorm R q.val ≤ M / R ^ 2
  zero : ∀ z ∈ S, 2 ≤ ‖z‖ → values q.val z = 0

/-- A hole source with the scaled Hölder bound on every annulus `s ≤ |z| ≤ 2s`, `R ≤ s ≤ 1`, and zero for `|z| ≥ 2` on the
whole plane. These are the hypotheses of the strip bounds in log-polar coordinates. -/
structure IsAnnularHoleSource {α : ℝ≥0} (S : Set ℂ) (R M : ℝ) (q : CompactFourSource α) : Prop extends
    IsHoleSource S R M q where
  annuli : ∀ s : Icc R 1, sourceScaledHolderNorm s.val (s.val ^ 2 • sourceRestriction
    {z : ℂ | z ∈ S ∧ s.val ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * s.val} q.val) ≤ M
  far : ∀ z : ℂ, 2 ≤ ‖z‖ → values q.val z = 0


section
variable {α : ℝ≥0} {S : Set ℂ} {R M : ℝ} {q : CompactFourSource α}

theorem IsHoleSource.band_mass (h : IsHoleSource S R M q) (hM : 0 ≤ M) (hR : 0 < R) (hR1 : R ≤ 1) :
    (∫ z in {z : ℂ | z ∈ S ∧ R ≤ ‖z‖ ∧ ‖z‖ ≤ 2}, |values q.val z| ∂volume) ≤
      (2 + |Real.log R| / Real.log 2) * (4 * Real.pi * M) := by
  classical
  obtain ⟨n, hn, s, hcover⟩ := exists_logarithmic_admissible_radial_cover hR hR1
  have he : {z : ℂ | z ∈ S ∧ R ≤ ‖z‖ ∧ ‖z‖ ≤ 2} =
      ⋃ i ∈ (Finset.univ : Finset (Option (Fin (n + 1)))), {z : ℂ | z ∈ S ∧ (s i).val ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * (s i).val} := by
    ext z
    constructor
    · intro hz
      obtain ⟨i, hi0, hi1⟩ := hcover ‖z‖ hz.2.1 hz.2.2
      exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨Finset.mem_univ i, hz.1, hi0, hi1⟩⟩
    · intro hz
      rcases Set.mem_iUnion.mp hz with ⟨i, hi⟩
      rcases Set.mem_iUnion.mp hi with ⟨_, hz⟩
      exact ⟨hz.1, (s i).property.1.trans hz.2.1, by linarith [hz.2.2, (s i).property.2]⟩
  rw [he]
  refine (physical_source_finite_cover_mass_le q.val Finset.univ _ (a := 2) fun i _ z hz => ?_).trans ?_
  · rw [mem_closedBall_zero_iff]
    linarith [hz.2.2, (s i).property.2]
  have hi (i : Option (Fin (n + 1))) :
      (∫ z in {z : ℂ | z ∈ S ∧ (s i).val ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * (s i).val}, |values q.val z| ∂volume) ≤ 4 * Real.pi * M := by
    have hs : 0 < (s i).val := hR.trans_le (s i).property.1
    refine (physical_source_mass_le q.val (a := 2 * (s i).val) (C := M / (s i).val ^ 2) (by positivity) (by positivity)
      (fun z hz => mem_closedBall_zero_iff.mpr hz.2.2) fun z hz => ?_).trans_eq (by field_simp; ring)
    refine (h.decay z hz.1 ((s i).property.1.trans hz.2.1)).trans ?_
    exact div_le_div_of_nonneg_left hM (by positivity) (pow_le_pow_left₀ hs.le hz.2.1 2)
  refine (Finset.sum_le_sum fun i _ => hi i).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  simp only [Finset.card_univ, Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  linarith

/-- The hypotheses of the estimates in lem:lift, with data norm `holeSourceDataNorm α R M`. -/
theorem IsHoleSource.lift_bounds (h : IsHoleSource S R M q) (hS : MeasurableSet S) (hα : 0 < (α : ℝ)) (hM : 0 ≤ M)
    (hR : 0 < R) (hR1 : R ≤ 1) :
    sourceScaledHolderNorm R q.val ≤ (holeResidualSharpCompactConstant α / R) * holeSourceDataNorm α R M ∧
    (∫ z in S, |values q.val z| ∂volume) ≤
      Real.pi * holeResidualSharpCompactConstant α * R * holeSourceDataNorm α R M +
        (2 + |Real.log R| / Real.log 2) *
          (4 * Real.pi * holeGlobalMetricResidualConstant α * R * holeSourceDataNorm α R M) := by
  have hG := holeGlobalMetricResidualConstant_pos hα
  have e1 : holeGlobalMetricResidualConstant α * R * holeSourceDataNorm α R M = M := by
    unfold holeSourceDataNorm
    field_simp
  have e2 : M ≤ holeResidualSharpCompactConstant α * R * holeSourceDataNorm α R M := by
    have e : holeResidualSharpCompactConstant α * R * holeSourceDataNorm α R M =
        10 * max 2 (filledRadialCutoffBound 1) * M := by
      unfold holeResidualSharpCompactConstant
      linear_combination 10 * max 2 (filledRadialCutoffBound 1) * e1
    rw [e]
    have := le_max_left 2 (filledRadialCutoffBound 1)
    nlinarith
  have hs : sourceScaledHolderNorm R q.val ≤ (holeResidualSharpCompactConstant α / R) * holeSourceDataNorm α R M := by
    refine h.scaled.trans ?_
    rw [div_le_iff₀ (by positivity)]
    refine e2.trans_eq ?_
    field_simp
  refine ⟨hs, ?_⟩
  refine (physical_source_end_mass_le_inner_add_band q.val hS (by linarith : R ≤ 2) h.zero).trans (add_le_add ?_ ?_)
  · have hN : 0 ≤ holeSourceDataNorm α R M := by unfold holeSourceDataNorm; positivity
    exact physical_source_inverse_radius_mass_le q.val hR (holeResidualSharpCompactConstant_nonneg hα) hN
      (fun z hz => mem_closedBall_zero_iff.mpr hz.2) fun z _ => (abs_values_le_sourceScaledHolderNorm hR.le q.val z).trans hs
  · refine (h.band_mass hM hR hR1).trans_eq ?_
    linear_combination (-(2 + |Real.log R| / Real.log 2) * (4 * Real.pi)) * e1

end

/-- A full cut in a correction of the filled sheet: traces zero up to the scaled norm of the field. -/
theorem correction_full_cut_traces_zero {d δ : ℝ} {α : ℝ≥0} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (hα1 : (α : ℝ) ≤ 1)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α) (t : Ici (filledDoublingA d)) (θ1 : ℝ)
    {S : ℝ} (hS : 0 < S) (hS1 : S ≤ 1) (hgap : S / filledDoublingScale d t.val < t.val - filledDoublingA d) {M : ℝ}
    (hM : filledPhysicalScaledPatchC2Norm d (filledDoublingScale_pos hd0 hd t.property) (t.val, θ1) S
      {w : filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val, θ1) | ‖w.val‖ ≤ S}
      (filledNativeCorrectionC2Jet hd0 hd hα1 hδ hδ1 C U) ≤ M) :
    FullCutTraces α d t.val θ1 S (filledNativeOmegaCorrection hd hα1 hδ hδ1 C U) (fun _ => 0) (fun _ => 0)
      ((256 * (1 + 2 * Real.exp 2) + 1) * (320 * M)) := by
  have hz : filledCylinderConstantC2Jet (filledDoublingA d) α 0 = 0 := by
    refine norm_le_zero_iff.mp ?_
    exact (norm_filledCylinderConstantC2Jet_le _ _ _).trans_eq abs_zero
  exact correction_full_cut_traces_of_patch hd0 hd hα1 hδ hδ1 C U t θ1 hS hS1 hgap (K := 0) (by rwa [hz, sub_zero])

theorem measurableSet_endDomain {d k : ℝ} (hk : 0 < k) (base : ℝ × ℝ) :
    MeasurableSet (filledDoublingComplexEndDomain d k base) := by
  have e : filledDoublingComplexEndDomain d k base = {w : ℂ | k * (filledDoublingA d - base.1) ≤ w.re} := by
    ext w
    exact mem_filledDoublingComplexEndDomain_iff hk base w
  rw [e]
  exact measurableSet_le measurable_const Complex.continuous_re.measurable

theorem far_height_gap {d R t : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (hR : 0 < R) (hR1 : R ≤ 1)
    (ht : filledDoublingA d + 7 ≤ t) : R / filledDoublingScale d t < t - filledDoublingA d := by
  have hk := filledDoublingScale_ge_half hd0 hd (by linarith : filledDoublingA d ≤ t)
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

section
variable {d δ R M : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (t : Ici (filledDoublingA d)) (θ0 : ℝ)
  (hR : 0 < R) (hR1 : R ≤ 1) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hδ : 0 < δ) (hδ1 : δ < 1) (hM : 0 ≤ M)
  {q : CompactFourSource α}
  (h : IsHoleSource (filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val, θ0)) R M q)
include hR hR1 hM h

/-- The pointwise bound of the solution. -/
theorem holeSource_global_value_bound (p : FilledCylinder (filledDoublingA d)) :
    |filledWeightedEndValue δ (filledPeriodizedCorrectionCLM hd0 hd hα hα1 hδ hδ1 t θ0 q).1
      (filledPeriodizedCorrectionCLM hd0 hd hα hα1 hδ hδ1 t θ0 q).2 p| ≤
      holeGlobalCorrectionValueBound α d t.val p.1.val R (holeSourceDataNorm α R M) := by
  have hG := holeGlobalMetricResidualConstant_pos hα
  have hN : 0 ≤ holeSourceDataNorm α R M := by unfold holeSourceDataNorm; positivity
  have hSm := measurableSet_endDomain (d := d) (filledDoublingScale_pos hd0.le hd t.property) (t.val, θ0)
  have hb := h.lift_bounds hSm hα hM hR hR1
  have hc := filledPeriodizedCorrectionCLM_spec hd0 hd hα hα1 hδ hδ1 t θ0 q
  have hcomp : HasCompactSupport (fun w : ℂ => values q.val w) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) 4) fun w hw => by
      rw [mem_closedBall_zero_iff]
      by_contra hcon
      exact hw (q.property w (not_le.mp hcon).le)
  have hint : Integrable (fun w : ℂ => |values q.val w|) volume := by
    simpa only [Real.norm_eq_abs] using ((values q.val).continuous.integrable_of_hasCompactSupport hcomp).norm
  exact filledPeriodizedCorrection_global_value_bound hd0 hd hδ hδ1 hα hα1 t θ0 q.val hint hR
    (holeResidualSharpCompactConstant_nonneg hα) hN
    (fun w => (abs_values_le_sourceScaledHolderNorm hR.le q.val w).trans hb.1) q.property h.zero hb.2 _
    (filledPeriodizedForcingCLM_values (δ := δ) hd0.le hd hα1.le t θ0 q) _ (fun p _ => hc.1 p) hc.2.1 p

include hd0 hd hα in
theorem holeSource_scaled : sourceScaledHolderNorm R q.val ≤
    (holeResidualSharpCompactConstant α / R) * holeSourceDataNorm α R M := by
  have hG := holeGlobalMetricResidualConstant_pos hα
  have hSm := measurableSet_endDomain (d := d) (filledDoublingScale_pos hd0.le hd t.property) (t.val, θ0)
  exact (h.lift_bounds hSm hα hM hR hR1).1

/-- **Traces on any half cut.** -/
theorem holeSourceField_half_traces {L : ℝ} (ht : t.val ≤ filledDoublingT d + L) (t1 : Ici (filledDoublingA d))
    (hcentre : t1.val = filledDoublingA d) (θ1 : ℝ) :
    HalfCutNeumannTraces α d t1.val θ1 R (holeSourceField hd0 hd hα hα1 hδ hδ1 t θ0 q) (fun _ => 0) (fun _ => 0)
      (receivingValueConormalTraceFactor * (1024 *
        |holeGlobalNativeStripPatchBound α δ L d t.val (filledDoublingA d + 2) R (holeSourceDataNorm α R M)|)) := by
  have hG := holeGlobalMetricResidualConstant_pos hα
  have hN : 0 ≤ holeSourceDataNorm α R M := by unfold holeSourceDataNorm; positivity
  obtain ⟨f, hf⟩ := exists_circleJet_norm α hN
  have hb := holeSource_scaled hd0 hd t θ0 hR hR1 hα hM h
  have hglobal := holeSource_global_value_bound hd0 hd t θ0 hR hR1 hα hα1 hδ hδ1 hM h
  let z := filledPeriodizedCorrectionCLM hd0 hd hα hα1 hδ hδ1 t θ0 q
  have hc := filledPeriodizedCorrectionCLM_spec hd0 hd hα hα1 hδ hδ1 t θ0 q
  have hk := filledDoublingScale_pos hd0.le hd t1.property
  have hklo := le_trans (filledDoublingC_lower hd) (filledDoublingScale_lower hd0.le hd t1.property)
  have hB := (filledPeriodizedCorrection_receiving_half_trace_bound hd0 hd hδ hδ1 hα hα1 t θ0 f hR hR1 ht q.val q.property
    _ (filledPeriodizedForcingCLM_values (δ := δ) hd0.le hd hα1.le t θ0 q) z.2 hc.2.2.2 (by rw [hf]; exact hb)
    (by rw [hf]; exact hglobal) hc.2.1 t1 hcentre θ1 R hR le_rfl ‖f‖ le_rfl).1
  rw [hf] at hB
  refine halfCut_traces_of_jets (correction_value_neumann hd0.le hd hα hα1.le hδ.le hδ1.le z.1 z.2 hc.2.1 t1 θ1 hk hklo hR hR1)
    (correction_value_reading hd0.le hd hα hα1.le hδ.le hδ1.le z.1 z.2 hc.2.1 t1 θ1 hk hklo hR hR1 hcentre)
    (correction_conormal_reading hd0.le hd hα hα1.le hδ.le hδ1.le z.1 z.2 hc.2.1 t1 θ1 hR hR1 hcentre) ?_
  refine le_trans (le_of_eq (congrArg (· + _) (norm_neg _).symm)) (hB.trans ?_)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
    receivingValueConormalTraceFactor_pos.le

/-- **Traces on any full cut**, the own cut included. -/
theorem holeSourceField_full_traces {L b : ℝ} (ht : t.val ≤ filledDoublingT d + L) (t1 : Ici (filledDoublingA d))
    (hfar : filledDoublingA d + 7 ≤ t1.val) (hb1 : t1.val + 2 ≤ b) (θ1 : ℝ) :
    FullCutTraces α d t1.val θ1 R (holeSourceField hd0 hd hα hα1 hδ hδ1 t θ0 q) (fun _ => 0) (fun _ => 0)
      ((256 * (1 + 2 * Real.exp 2) + 1) * (320 * (512 *
        |holeGlobalNativeStripPatchBound α δ L d t.val b R (holeSourceDataNorm α R M)|))) := by
  have hG := holeGlobalMetricResidualConstant_pos hα
  have hN : 0 ≤ holeSourceDataNorm α R M := by unfold holeSourceDataNorm; positivity
  obtain ⟨f, hf⟩ := exists_circleJet_norm α hN
  have hb := holeSource_scaled hd0 hd t θ0 hR hR1 hα hM h
  have hglobal := holeSource_global_value_bound hd0 hd t θ0 hR hR1 hα hα1 hδ hδ1 hM h
  let z := filledPeriodizedCorrectionCLM hd0 hd hα hα1 hδ hδ1 t θ0 q
  have hc := filledPeriodizedCorrectionCLM_spec hd0 hd hα hα1 hδ hδ1 t θ0 q
  have hk1 := filledDoublingScale_pos hd0.le hd t1.property
  have hklo := filledDoublingScale_ge_half hd0.le hd t1.property
  refine correction_full_cut_traces_zero hd0.le hd hα1.le hδ.le hδ1.le z.1 z.2 t1 θ1 hR hR1
    (far_height_gap hd0.le hd hR hR1 hfar) ?_
  have hp := filledPhysicalScaledPatchC2Norm_of_global_strip hk1 hklo hR le_rfl hα1.le (t1.val, θ1)
    {w : filledDoublingComplexEndDomain d (filledDoublingScale d t1.val) (t1.val, θ1) | ‖w.val‖ ≤ R}
    (filledNativeCorrectionC2Jet hd0.le hd hα1.le hδ.le hδ1.le z.1 z.2) (b := b) (fun w hw => by
      change t1.val + w.val.re / filledDoublingScale d t1.val ≤ b
      have h1 : w.val.re ≤ 1 := (Complex.re_le_norm _).trans (le_trans hw hR1)
      have h2 : w.val.re / filledDoublingScale d t1.val ≤ 2 := by rw [div_le_iff₀ hk1]; linarith
      linarith)
    (B := holeGlobalNativeStripPatchBound α δ L d t.val b R ‖f‖) (fun D hD h hh hhR =>
      filledPeriodizedCorrection_global_native_strip_C2_bound hd0 hd hδ hδ1 hα hα1 t θ0 f hR hR1 ht q.val
        q.property (filledPeriodizedForcingCLM (δ := δ) hd0.le hd hα1.le t θ0 q)
        (filledPeriodizedForcingCLM_values hd0.le hd hα1.le t θ0 q) z.2 hc.2.2.2 (by rw [hf]; exact hb)
        (by rw [hf]; exact hglobal) D hD hh hhR)
  rw [hf] at hp
  exact hp.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))

end

/-- **The rate on all cuts**, for the solution with a source near one centre of height at most `T + 1`: at most
`B (1 + |log R|)^44 M`, with `B` independent of `d`, `R`, the centres and the source. -/
theorem holeSourceField_mixed_trace_rate {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ C : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) (hC : 1 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {d R M : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (t : Ici (filledDoublingA d)) (θ0 : ℝ),
      t.val ≤ filledDoublingT d + 1 → 0 < R → R ≤ 1 → 1 / |d| ≤ C * (1 + |Real.log R|) →
      0 ≤ M → ∀ q : CompactFourSource α,
      IsHoleSource (filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val, θ0)) R M q →
        (∀ θ1, HalfCutNeumannTraces α d (filledDoublingA d) θ1 R (holeSourceField hd0 hd hα hα1 hδ hδ1 t θ0 q)
          (fun _ => 0) (fun _ => 0) (B * (1 + |Real.log R|) ^ 44 * M)) ∧
        ∀ t1 θ1, filledDoublingA d + 7 ≤ t1 → t1 ≤ filledDoublingT d + 1 →
          FullCutTraces α d t1 θ1 R (holeSourceField hd0 hd hα hα1 hδ hδ1 t θ0 q)
            (fun _ => 0) (fun _ => 0) (B * (1 + |Real.log R|) ^ 44 * M) := by
  obtain ⟨B, hB, hrate⟩ := receiving_trace_bound_rate (L := 1) hα hδ hδ1 zero_le_one hC
  have hG := holeGlobalMetricResidualConstant_pos hα
  have hF := receivingValueConormalTraceFactor_pos
  set A : ℝ := (256 * (1 + 2 * Real.exp 2) + 1) * (320 * 512) / (receivingValueConormalTraceFactor * 1024) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨(1 + A) * (B / holeGlobalMetricResidualConstant α), by positivity, ?_⟩
  intro d R M hd0 hd t θ0 ht hR hR1 hdY hM q hq
  have hN : 0 ≤ holeSourceDataNorm α R M := by unfold holeSourceDataNorm; positivity
  have hAT := doublingA_le_T hd0 hd
  have e : B * R * (1 + |Real.log R|) ^ 44 * holeSourceDataNorm α R M =
      B / holeGlobalMetricResidualConstant α * (1 + |Real.log R|) ^ 44 * M := by
    unfold holeSourceDataNorm
    field_simp
  have hE : 0 ≤ B / holeGlobalMetricResidualConstant α * (1 + |Real.log R|) ^ 44 * M := by positivity
  refine ⟨fun θ1 => ?_, fun t1 θ1 h7 h1 => ?_⟩
  · refine (holeSourceField_half_traces hd0 hd t θ0 hR hR1 hα hα1 hδ hδ1 hM hq ht (boundaryHeight d) rfl θ1).mono ?_
    refine (hrate hd0 hd t.property ht ⟨by linarith, by linarith⟩ hR hdY hN).trans ?_
    rw [e]
    linarith [mul_nonneg hA0 hE]
  · refine (holeSourceField_full_traces hd0 hd t θ0 hR hR1 hα hα1 hδ hδ1 hM hq ht ⟨t1, by
      change filledDoublingA d ≤ t1; linarith⟩ h7 (b := filledDoublingT d + 1 + 2) (by linarith) θ1).mono ?_
    have h2 := hrate hd0 hd t.property ht (b := filledDoublingT d + 1 + 2) ⟨by linarith, le_rfl⟩ hR hdY hN
    rw [e] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hA0
    refine le_trans (le_of_eq ?_) (h3.trans ?_)
    · rw [hA]
      field_simp
    · linarith

/-- **Traces of the solutions of lem:filled on full cuts.** -/
theorem farSourceField_full_traces {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {d R : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (t1 θ1 : ℝ),
      filledDoublingA d + 7 ≤ t1 → 0 < R → R ≤ 1 → ∀ F : FilledCylinderSource (filledDoublingA d) α,
        FullCutTraces α d t1 θ1 R (farSourceField hd0 hd hα hα1 hδ hδ1 F) (fun _ => 0) (fun _ => 0)
          (B * (1 + |d|⁻¹) * ‖F‖) := by
  have hK := filledCylinderCompleteC2Constant_nonneg α hδ hδ1
  have hΩ : 0 ≤ filledOmegaC2JetBound :=
    (norm_nonneg _).trans (norm_filledOmegaC2Jet_le (d := 1 / 2) (α := α) (FilledRange.of_nonneg (by norm_num)) le_rfl hα1.le)
  refine ⟨(256 * (1 + 2 * Real.exp 2) + 1) * (320 * (46080 * (8 * filledOmegaC2JetBound *
    (16 * filledCylinderCompleteC2Constant α δ)))), by positivity, ?_⟩
  intro d R hd0 hd t1 θ1 h7 hR hR1 F
  let z := filledDoublingInverseCLM hd0 hd hα hα1 hδ hδ1 F
  have hc := filledDoublingInverseCLM_spec hd0 hd hα hα1 hδ hδ1 F
  let t : Ici (filledDoublingA d) := ⟨t1, by change filledDoublingA d ≤ t1; linarith⟩
  have hk := filledDoublingScale_pos hd0.le hd t.property
  have h2 := filledPhysicalScaledPatchC2Norm_le_norm d hk (filledDoublingScale_ge_half hd0.le hd t.property) hR.le hR1
    (t.val, θ1) hα1.le {w : filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val, θ1) | ‖w.val‖ ≤ R}
    (filledNativeCorrectionC2Jet hd0.le hd hα1.le hδ.le hδ1.le z.1 z.2)
  have h3 := norm_filledNativeCorrectionC2Jet_le hd0.le hd hα1.le hδ.le hδ1.le z.1 z.2
  have h4 : |z.1| + 16 * ‖z.2‖ ≤ 16 * (filledCylinderCompleteC2Constant α δ * (1 + |d|⁻¹) * ‖F‖) := by
    have := hc.2.2.2.1
    have h0 := abs_nonneg z.1
    change |z.1| + ‖z.2‖ ≤ _ at this
    linarith
  have h5 := h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
  refine (correction_full_cut_traces_zero hd0.le hd hα1.le hδ.le hδ1.le z.1 z.2 t θ1 hR hR1
    (far_height_gap hd0.le hd hR hR1 h7) (h2.trans (mul_le_mul_of_nonneg_left h5 (by norm_num)))).mono (le_of_eq ?_)
  ring


end Steklov.Realization.Analytic
