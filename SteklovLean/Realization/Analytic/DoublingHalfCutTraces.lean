module

public import SteklovLean.Realization.Analytic.ArticleDoublingHalfCentreSeparation
public import SteklovLean.Realization.Analytic.ArticleHalfCentreCanonicalCrossMatrix
public import SteklovLean.Realization.Analytic.CanonicalHalfDataTraceReadings
public import SteklovLean.Realization.Analytic.FilledHalfCutSourceTraceBound
public import SteklovLean.Realization.Analytic.FilledNativeHalfConormalErrorJet
public import SteklovLean.Realization.Analytic.HalfDataLinearLiftNeumann
public import SteklovLean.Realization.Analytic.OtherCutLiftTraces

@[expose] public section

/-! Traces with leading terms at a cut, and the traces of the lift from a half cut at its own cut and at the other half
cuts, in the form used for the collected statement of lem:lift in the doubling. -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory Filter Interface
local instance localInstance_7ce47061_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The value and the scaled conormal derivative of `u` on the circle of radius `S` around the full centre `(t₁, θ₁)`
are `v` and `w` up to errors with total norm at most `M` in `C^{2,α}` and `C^{1,α}`. -/
def FullCutTraces (α : ℝ≥0) (d t1 θ1 S : ℝ) (u : ℝ × ℝ → ℝ) (v w : AddCircle (2 * Real.pi) → ℝ) (M : ℝ) : Prop :=
  ∃ (V : CircleC2Jet α) (W : CircleC1Jet α), ‖V‖ + ‖W‖ ≤ M ∧ ∀ θ : AddCircle (2 * Real.pi),
    u (filledPhysicalRadialCurve (filledDoublingScale d t1) (t1, θ1) θ S) = v θ + V.val.1 θ ∧
    filledPhysicalCutScaledConormalTrace d (filledDoublingScale d t1) (t1, θ1) θ S u = w θ + values W.val.1 θ

/-- The same on the half circle around a half centre. -/
def HalfCutTraces (α : ℝ≥0) (d t1 θ1 S : ℝ) (u : ℝ × ℝ → ℝ) (v w : NeckHalfAngle → ℝ) (M : ℝ) : Prop :=
  ∃ (V : HalfIntervalC2Jet α) (W : HalfIntervalC1Jet α), ‖V‖ + ‖W‖ ≤ M ∧ ∀ x : NeckHalfAngle,
    u (filledPhysicalRadialCurve (filledDoublingScale d t1) (t1, θ1) (x.val : AddCircle (2 * Real.pi)) S) =
      v x + V.val.1 x ∧
    filledPhysicalCutScaledConormalTrace d (filledDoublingScale d t1) (t1, θ1) (x.val : AddCircle (2 * Real.pi)) S u =
      w x + W.val.1 x

theorem FullCutTraceBound.traces {α : ℝ≥0} {d t1 θ1 S M M' : ℝ} {u : ℝ × ℝ → ℝ}
    (h : FullCutTraceBound α d t1 θ1 S u M) (hM : M ≤ M') : FullCutTraces α d t1 θ1 S u 0 0 M' := by
  obtain ⟨V, W, h1, h2⟩ := h
  exact ⟨V, W, h1.trans hM, fun θ => ⟨(h2 θ).1.trans (zero_add _).symm, (h2 θ).2.trans (zero_add _).symm⟩⟩

theorem HalfCutTraceBound.traces {α : ℝ≥0} {d t1 θ1 S M M' : ℝ} {u : ℝ × ℝ → ℝ}
    (h : HalfCutTraceBound α d t1 θ1 S u M) (hM : M ≤ M') : HalfCutTraces α d t1 θ1 S u 0 0 M' := by
  obtain ⟨V, W, h1, h2⟩ := h
  exact ⟨V, W, h1.trans hM, fun θ => ⟨(h2 θ).1.trans (zero_add _).symm, (h2 θ).2.trans (zero_add _).symm⟩⟩

/-- **The traces of the lift from a half cut at its own cut**, with the metric conormal derivative. -/
theorem halfDataLiftValue_own_conormal {d δ R L : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d ≤ 1 / 2)
    (t : Ici (filledDoublingA d)) (θ0 : ℝ) (hcentre : t.val = filledDoublingA d) (hR : 0 < R) (hR1 : R ≤ 1)
    (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hδ : 0 < δ) (hδ1 : δ < 1) (ht : t.val ≤ filledDoublingT d + L)
    (f : HalfMeanZeroC2Jet α) :
    HalfCutTraces α d t.val θ0 R (halfDataLiftValue hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f)
      (fun x => f.val.val.val.1 x)
      (fun x => values (poissonNormalHolderCLM hα hα1 (halfMeanZeroC2ExtensionCLM α f).val).val.1
        (x.val : AddCircle (2 * Real.pi)))
      (holeBoundaryTraceErrorBound α δ L d t.val R ‖halfMeanZeroC2ExtensionCLM α f‖ +
        holeConormalErrorBound α δ L d t.val R ‖halfMeanZeroC2ExtensionCLM α f‖) := by
  have hq := halfBoundaryResidualCLM_spec hd0.le hd t θ0 hcentre hR hR1 hα hα1 (halfMeanZeroC2ExtensionCLM α f)
  have hc := halfBoundaryCorrectionCLM_spec hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 (halfMeanZeroC2ExtensionCLM α f)
  have hb := filledHalfCutErrorJets_bound_from_source hd0 hd hα hα1 hδ hδ1 t hcentre θ0 hR hR1 ht
    (halfMeanZeroC2ExtensionCLM α f).val _
    (halfBoundaryCompactResidual_integrable hd0 hd t θ0 hcentre hR hR1 hα hα1 (halfMeanZeroC2ExtensionCLM α f))
    hq.2.2.2.2.2.1 hq.2.2.2.2.2.2.1 (halfBoundaryCompactResidualCLM hd0 hd t θ0 hcentre hR hR1 hα hα1
      (halfMeanZeroC2ExtensionCLM α f)).property hq.2.2.1
    (halfBoundaryCompactResidual_mass_le hd0 hd t θ0 hcentre hR hR1 hα hα1 (halfMeanZeroC2ExtensionCLM α f))
    _ _ _ (filledPeriodizedForcingCLM_values hd0.le hd hα1.le t θ0 _) hc.1 hc.2.1 hc.2.2.2
  have hV := hb.1
  have hW := filledNativeHalfConormalErrorJet_norm_le hd0.le hd hα hα1 hδ.le hδ1.le _ _ hc.2.1 t θ0 hR hR1
    (halfMeanZeroC2ExtensionCLM α f).val hb.2
  refine ⟨_, _, add_le_add ((le_add_of_nonneg_right (norm_nonneg _)).trans hV) hW, fun x => ⟨?_, ?_⟩⟩
  · have h1 := halfDataTraceErrorJets_value hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f x
    have hk := filledDoublingScale_pos hd0.le hd t.property
    have h2 := halfDataLiftLinearMap_real hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f
      ⟨(filledPhysicalRadialCurve (filledDoublingScale d t.val) (t.val, θ0) (x.val : AddCircle (2 * Real.pi)) R).1,
        holePolarPoint_half_mem_end hk hR.le (t.val, θ0) hcentre x⟩
      (filledPhysicalRadialCurve (filledDoublingScale d t.val) (t.val, θ0) (x.val : AddCircle (2 * Real.pi)) R).2
    exact h2.symm.trans (sub_eq_iff_eq_add'.mp h1)
  · have h1 := filledNativeHalfConormalErrorJet_value hd0.le hd hα hα1 hδ.le hδ1.le _ _ hc.2.1 t hcentre θ0 hR hR1
      (halfMeanZeroC2ExtensionCLM α f).val x
    exact sub_eq_iff_eq_add'.mp h1.symm

/-- Rate of the own-cut errors: `O*(R)`. -/
theorem half_own_trace_rate {α : ℝ≥0} (hα : 0 < (α : ℝ)) {δ L C : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {d t R N : ℝ}, FilledPole d → d ≤ 1 / 2 → filledDoublingA d ≤ t → t ≤ filledDoublingT d + L →
      0 < R → R ≤ 1 → 1 / |d| ≤ C * (1 + |Real.log R|) → 0 ≤ N →
      holeBoundaryTraceErrorBound α δ L d t R N + holeConormalErrorBound α δ L d t R N ≤
        B * R * (1 + |Real.log R|) ^ 43 * N ∧
      256 * (1 + 2 * Real.exp 2) * R * (|poissonNormalHolderConstant α| * N) +
        (256 * (1 + 2 * Real.exp 2) + 1) * holeNativeTraceErrorBound α δ L d t R N ≤
        B * R * (1 + |Real.log R|) ^ 43 * N := by
  have hrate := holeNativeTraceErrorBound_rate (L := L) hα hδ hδ1 hC
  obtain ⟨B, hB, hrate⟩ := hrate
  set A := 256 * (1 + 2 * Real.exp 2) with hA
  have hA0 : 0 ≤ A := by positivity
  set P := |poissonNormalHolderConstant α| with hP
  have hP0 : 0 ≤ P := abs_nonneg _
  refine ⟨A * P + (2 * A + 4) * B, by positivity, ?_⟩
  intro d t R N hd0 hd ht0 ht hR hR1 hdY hN
  have h := hrate hd0 hd ht0 ht hR hR1 hdY hN
  have hY : 1 ≤ (1 + |Real.log R|) ^ 43 := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
  set E := B * R * (1 + |Real.log R|) ^ 43 * N with hE
  have hE0 : 0 ≤ E := by positivity
  have h1 : A * R * (P * N) ≤ A * P * (R * (1 + |Real.log R|) ^ 43 * N) := by
    calc A * R * (P * N) = A * P * (R * 1 * N) := by ring
      _ ≤ _ := by gcongr
  have h2 : holeBoundaryTraceErrorBound α δ L d t R N = 2 * holeNativeTraceErrorBound α δ L d t R N := by
    unfold holeBoundaryTraceErrorBound holeReflectedNativeCorrectionPatchBound holeNativeTraceErrorBound; ring
  have h3 : A * R * (2 * holeNativeTraceErrorBound α δ L d t R N) ≤ 2 * A * E := by
    calc A * R * (2 * holeNativeTraceErrorBound α δ L d t R N) ≤ A * R * (2 * E) := by gcongr
      _ ≤ A * 1 * (2 * E) := by gcongr
      _ = _ := by ring
  have h4 : (A * P + (2 * A + 4) * B) * R * (1 + |Real.log R|) ^ 43 * N =
      A * P * (R * (1 + |Real.log R|) ^ 43 * N) + (2 * A + 4) * E := by rw [hE]; ring
  have h5 := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ A + 1)
  rw [h4]
  constructor
  · unfold holeConormalErrorBound
    rw [h2, ← hA, ← hP]
    have h6 : A * R * (P * N + 2 * holeNativeTraceErrorBound α δ L d t R N) =
        A * R * (P * N) + A * R * (2 * holeNativeTraceErrorBound α δ L d t R N) := by ring
    rw [h6]; linarith
  · have h7 : 0 ≤ A * E := mul_nonneg hA0 hE0
    linarith

/-- One entry of the matrix of traces between half cuts, in the form with zero leading terms. -/
theorem crossTraceEntry_traces {b : ℕ} {d δ R : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (t : Ici (filledDoublingA d)) (θ : Fin b → ℝ)
    (hcentre : t.val = filledDoublingA d) (hR : 0 < R) (hR1 : R ≤ 1) (F : Fin b → HalfMeanZeroC2Jet α) {M M' : ℝ}
    (hM : M ≤ M') (i j : Fin b)
    (h : Nonempty (ArticleHalfCentreCanonicalCrossTraceEntry hd0 hd hδ hδ1 hα hα1 t θ hcentre hR hR1 F M i j)) :
    HalfCutTraces α d t.val (θ j) R (halfDataLiftValue hd0 hd t (θ i) hcentre hR hR1 hα hα1 hδ hδ1 (F i)) 0 0
      (M' * R * (1 + |Real.log R|) ^ 2 * ‖F i‖) := by
  refine h.elim fun e => ⟨e.valueJet, e.conormalJet, e.norm_bound.trans ?_, fun x =>
    ⟨(e.value_reading x).symm.trans (zero_add _).symm, (e.conormal_reading x).symm.trans (zero_add _).symm⟩⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM hR.le)
    (sq_nonneg _)) (norm_nonneg _)

/-- Representatives of all angles with two prescribed ones. -/
theorem exists_angle_representatives {β : ℕ} (A : Fin β → AddCircle (2 * Real.pi)) {i j : Fin β} (hij : i ≠ j)
    {θ0 θ1 : ℝ} (e0 : (θ0 : AddCircle (2 * Real.pi)) = A i) (e1 : (θ1 : AddCircle (2 * Real.pi)) = A j) :
    ∃ θ : Fin β → ℝ, (∀ l, (θ l : AddCircle (2 * Real.pi)) = A l) ∧ θ i = θ0 ∧ θ j = θ1 := by
  classical
  choose r hr using fun l => QuotientAddGroup.mk_surjective (A l)
  refine ⟨Function.update (Function.update r i θ0) j θ1, fun l => ?_, ?_, Function.update_self _ _ _⟩
  · by_cases h2 : l = j
    · subst h2; rw [Function.update_self]; exact e1
    · rw [Function.update_of_ne h2]
      by_cases h1 : l = i
      · subst h1; rw [Function.update_self]; exact e0
      · rw [Function.update_of_ne h1]; exact hr l
  · rw [Function.update_of_ne hij, Function.update_self]

theorem HalfCutTraces.mono {α : ℝ≥0} {d t1 θ1 S M M' : ℝ} {u : ℝ × ℝ → ℝ} {v w : NeckHalfAngle → ℝ}
    (h : HalfCutTraces α d t1 θ1 S u v w M) (hM : M ≤ M') : HalfCutTraces α d t1 θ1 S u v w M' := by
  obtain ⟨V, W, h1, h2⟩ := h
  exact ⟨V, W, h1.trans hM, h2⟩

theorem FullCutTraces.mono {α : ℝ≥0} {d t1 θ1 S M M' : ℝ} {u : ℝ × ℝ → ℝ} {v w : AddCircle (2 * Real.pi) → ℝ}
    (h : FullCutTraces α d t1 θ1 S u v w M) (hM : M ≤ M') : FullCutTraces α d t1 θ1 S u v w M' := by
  obtain ⟨V, W, h1, h2⟩ := h
  exact ⟨V, W, h1.trans hM, h2⟩

/-- Half cut to half cut at one fixed `d`, with the constant `K (1/d)^41`. -/
theorem half_to_half_traces_at {ι : Type*} {β : ℕ} (offsets : ExactDoublingCentreOffsets ι)
    (halfAngles : ExactDoublingHalfCentreAngles β) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {d δ gap : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (hd0 : 0 < d) (hd : d ≤ 1 / 2)
    (hR : 0 < articleDoublingCutRadius offsets d) (hsmall : 2 * articleDoublingCutRadius offsets d < 1)
    (hR1 : articleDoublingCutRadius offsets d ≤ 1)
    (hgeo : ∀ i j : Fin β, i ≠ j → ∃ θi θj : ℝ, (θi : AddCircle (2 * Real.pi)) = halfAngles.angle d i ∧
      (θj : AddCircle (2 * Real.pi)) = halfAngles.angle d j ∧
      articleDoublingCutRadius offsets d + (filledDoublingScale d (filledDoublingA d) /
        filledDoublingScale d (filledDoublingA d)) * articleDoublingCutRadius offsets d <
        filledDoublingScale d (filledDoublingA d) * dist (filledDoublingA d, (θj : AddCircle (2 * Real.pi)))
          (filledDoublingA d, (θi : AddCircle (2 * Real.pi))))
    (hgap : 0 < gap) (hang : ∀ i j : Fin β, i ≠ j → gap ≤ dist (halfAngles.angle d i) (halfAngles.angle d j))
    (t : Ici (filledDoublingA d)) (hcentre : t.val = filledDoublingA d) (i j : Fin β) (hij : i ≠ j) (θ0 θ1 : ℝ)
    (e0 : (θ0 : AddCircle (2 * Real.pi)) = halfAngles.angle d i)
    (e1 : (θ1 : AddCircle (2 * Real.pi)) = halfAngles.angle d j) (f : HalfMeanZeroC2Jet α) :
    HalfCutTraces α d (filledDoublingA d) θ1 (articleDoublingCutRadius offsets d)
      (halfDataLiftValue hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f) 0 0
      (max (articleBoundaryReceivingPolynomialConstant α δ 0) (articleBoundaryReceivingPolynomialConstant α δ (gap / 8)) *
        (1 / d) ^ 41 * articleDoublingCutRadius offsets d *
          (1 + |Real.log (articleDoublingCutRadius offsets d)|) ^ 2 * ‖f‖) := by
  have hrep := exists_angle_representatives (halfAngles.angle d) hij e0 e1
  obtain ⟨θ, hθ, rfl, rfl⟩ := hrep
  obtain ⟨t, htp⟩ := t
  change t = filledDoublingA d at hcentre
  subst hcentre
  have hm := exact_doubling_half_centres_canonical_cross_trace_matrix_of_representatives offsets halfAngles hd0 hd hδ
    hδ1 hα hα1 hR hsmall hR1 hgeo θ hθ (fun _ => f)
  obtain ⟨M, hM, _, hent⟩ := hm
  have hrate := articleHalfCentreCanonicalCrossTraceRateConstant_le_inverse_neck_forty_one hd0 hd hδ hδ1 hα hα1 hgap
    (halfAngles.angle d) hang ⟨filledDoublingA d, htp⟩ rfl θ hθ
  rw [abs_of_pos hd0] at hrate
  exact crossTraceEntry_traces hd0 hd hδ hδ1 hα hα1 ⟨filledDoublingA d, htp⟩ θ rfl hR hR1 (fun _ => f)
    (hM.le.trans hrate) i j (hent i j hij)

/-- The scalar step from `K (1/d)^41` to the logarithmic rate. -/
theorem inverse_neck_to_log_rate {K' K C X Y R N : ℝ} (hK : K' ≤ K) (hK0 : 0 ≤ K) (hX : 0 ≤ X) (hXY : X ≤ C * Y)
    (hR : 0 ≤ R) (hN : 0 ≤ N) : K' * X ^ 41 * R * Y ^ 2 * N ≤ K * C ^ 41 * R * Y ^ 43 * N := by
  calc K' * X ^ 41 * R * Y ^ 2 * N ≤ K * (C * Y) ^ 41 * R * Y ^ 2 * N := by gcongr
    _ = _ := by ring

/-- The facts about small `d` used for the traces between half cuts, with all constants chosen in advance. -/
theorem half_to_half_small_d {ι : Type*} {β : ℕ} (offsets : ExactDoublingCentreOffsets ι)
    (halfAngles : ExactDoublingHalfCentreAngles β) :
    ∃ gap C : ℝ, 0 < gap ∧ 0 ≤ C ∧ ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      (∀ i j : Fin β, i ≠ j → ∃ θi θj : ℝ, (θi : AddCircle (2 * Real.pi)) = halfAngles.angle d i ∧
        (θj : AddCircle (2 * Real.pi)) = halfAngles.angle d j ∧
        articleDoublingCutRadius offsets d + (filledDoublingScale d (filledDoublingA d) /
          filledDoublingScale d (filledDoublingA d)) * articleDoublingCutRadius offsets d <
          filledDoublingScale d (filledDoublingA d) * dist (filledDoublingA d, (θj : AddCircle (2 * Real.pi)))
            (filledDoublingA d, (θi : AddCircle (2 * Real.pi)))) ∧
      (∀ i j : Fin β, i ≠ j → gap ≤ dist (halfAngles.angle d i) (halfAngles.angle d j)) ∧
      1 / d ≤ C * (1 + |Real.log (articleDoublingCutRadius offsets d)|) ∧
      2 * articleDoublingCutRadius offsets d < 1 := by
  have hgap := exact_doubling_half_centres_eventually_true_seed_receiver_gap offsets halfAngles
  obtain ⟨_, _, hgap⟩ := hgap
  have hang := exact_doubling_half_centres_eventually_uniformly_angle_separated halfAngles
  obtain ⟨gap, hgap0, hang⟩ := hang
  have hC0 : 0 ≤ 2 / offsets.coupling := (div_pos two_pos offsets.coupling_pos).le
  refine ⟨gap, 2 * (2 / offsets.coupling) * (1 + |Real.log (5 / 2)|), hgap0, by positivity, ?_⟩
  filter_upwards [hgap, hang, exact_doubling_inverse_parameter_le_log_waist offsets, offsets.waistScale_pos,
    exact_doubling_cut_radius_eventually_lt offsets (ε := 1 / 2) (by norm_num)]
    with d hgeo hang hpole hτ hsmall
  refine ⟨hgeo.2, hang, ?_, by linarith⟩
  rw [one_div] at hpole ⊢
  exact article_pole_le_cut_log hτ hC0 hpole

/-- **From a half cut to the other half cuts of the doubling**, for every datum with one constant. -/
theorem doubling_half_to_half_traces {ι : Type*} {β : ℕ} (offsets : ExactDoublingCentreOffsets ι)
    (halfAngles : ExactDoublingHalfCentreAngles β) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∀ (hd0 : 0 < d) (hd : d ≤ 1 / 2)
      (hR : 0 < articleDoublingCutRadius offsets d) (hR1 : articleDoublingCutRadius offsets d ≤ 1)
      (t : Ici (filledDoublingA d)) (hcentre : t.val = filledDoublingA d) (i j : Fin β), i ≠ j → ∀ θ0 θ1 : ℝ,
      (θ0 : AddCircle (2 * Real.pi)) = halfAngles.angle d i →
      (θ1 : AddCircle (2 * Real.pi)) = halfAngles.angle d j → ∀ f : HalfMeanZeroC2Jet α,
      HalfCutTraces α d (filledDoublingA d) θ1 (articleDoublingCutRadius offsets d)
        (halfDataLiftValue hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f) 0 0
        (B * articleDoublingCutRadius offsets d *
          (1 + |Real.log (articleDoublingCutRadius offsets d)|) ^ 43 * ‖f‖) := by
  refine (half_to_half_small_d offsets halfAngles).elim fun gap h => h.elim fun C h => ?_
  refine ⟨|max (articleBoundaryReceivingPolynomialConstant α δ 0)
    (articleBoundaryReceivingPolynomialConstant α δ (gap / 8))| * C ^ 41,
    mul_nonneg (abs_nonneg _) (pow_nonneg h.2.1 _), h.2.2.mono fun d hev => ?_⟩
  intro hd0 hd hR hR1 t hcentre i j hij θ0 θ1 e0 e1 f
  exact (half_to_half_traces_at offsets halfAngles hα hα1 hδ hδ1 hd0 hd hR hev.2.2.2 hR1 hev.1 h.1 hev.2.1
    t hcentre i j hij θ0 θ1 e0 e1 f).mono (inverse_neck_to_log_rate (le_abs_self _) (abs_nonneg _)
      (one_div_nonneg.mpr hd0.le) hev.2.2.1 hR.le (norm_nonneg f))


end Steklov.Realization.Analytic
