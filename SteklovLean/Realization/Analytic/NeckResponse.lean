module

public import SteklovLean.Realization.Analytic.MixTransmission
public import SteklovLean.Realization.Analytic.NeckHalfAbsDerivativeBounds
public import SteklovLean.Realization.Analytic.NeckRadialMode

@[expose] public section

/-! All homogeneous solutions on one neck: the radial field `c Z + c♯ Z♯` plus the solution of lem:neckDN with nonconstant end values.
The value and the outgoing derivative at both ends are given exactly, and every pair of end values is attained. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set MeasureTheory Interface
local instance localInstance_0b3cc19d_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The sign `±1` of an end, and its height `±S`. -/
def endSign (right : Bool) : ℝ := if right then 1 else -1

theorem cylinderEndpoint_val {S : ℝ} (hS : 0 < S) (right : Bool) : (cylinderEndpoint hS right).val = endSign right * S := by
  cases right <;> simp [cylinderEndpoint, endSign]

/-- The component of a pair at an end: the first one on the left. -/
def endPart {X : Type*} (right : Bool) (p : X × X) : X := if right then p.2 else p.1

theorem IsFullNeckHomogeneous.add {χ : ForceProfileCutoff} {S : ℝ} {hS : 0 < S} {α : ℝ≥0} {U V : NeckC2HolderJet hS.le α} {z w : ℝ × ℝ}
    (hU : IsFullNeckHomogeneous χ hS U z) (hV : IsFullNeckHomogeneous χ hS V w) : IsFullNeckHomogeneous χ hS (U + V) (z + w) := by
  constructor
  · intro t ht θ
    rw [neckCompatibleJacobiSlice_add, hU.equation t ht, hV.equation t ht, Prod.fst_add, Prod.snd_add]
    ring
  · intro sine
    have h : fullNeckGauge hS (U + V) sine = fullNeckGauge hS U sine + fullNeckGauge hS V sine := by
      unfold fullNeckGauge
      change 2 * continuousAngularMomentCLM sine 1 (neckSourceAngularSliceCLM α _ (U.val.1 + V.val.1)) = _
      rw [map_add, map_add, mul_add]
    rw [h, hU.gauge, hV.gauge, add_zero]

theorem half_sine_integral_add (F G : C(AddCircle (2 * Real.pi), ℝ)) :
    (2 / Real.pi) * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.sin θ * (F (θ : AddCircle (2 * Real.pi)) + G (θ : AddCircle (2 * Real.pi))) =
      (2 / Real.pi) * (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.sin θ * F (θ : AddCircle (2 * Real.pi))) +
        (2 / Real.pi) * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.sin θ * G (θ : AddCircle (2 * Real.pi)) := by
  have hc (H : C(AddCircle (2 * Real.pi), ℝ)) : IntervalIntegrable (fun θ : ℝ => Real.sin θ * H (θ : AddCircle (2 * Real.pi)))
      volume (-(Real.pi / 2)) (Real.pi / 2) :=
    (Real.continuous_sin.mul (H.continuous.comp (AddCircle.continuous_mk' _))).intervalIntegrable _ _
  rw [← mul_add, ← intervalIntegral.integral_add (hc F) (hc G)]
  simp only [mul_add]

theorem IsHalfNeckHomogeneous.add {χ : ForceProfileCutoff} {S : ℝ} {hS : 0 < S} {α : ℝ≥0}
    {U V : neckAngularInvariantJetSubmodule hS.le α} {z w : ℝ}
    (hU : IsHalfNeckHomogeneous χ hS U z) (hV : IsHalfNeckHomogeneous χ hS V w) : IsHalfNeckHomogeneous χ hS (U + V) (z + w) := by
  constructor
  · intro t ht x
    refine (neckCompatibleJacobiSlice_add U.val V.val t _).trans ?_
    rw [hU.equation t ht, hV.equation t ht]
    ring
  · have h : halfNeckGauge hS (U + V).val = halfNeckGauge hS U.val + halfNeckGauge hS V.val :=
      half_sine_integral_add (neckSourceAngularSliceCLM α ⟨0, by linarith, hS.le⟩ U.val.val.1)
        (neckSourceAngularSliceCLM α ⟨0, by linarith, hS.le⟩ V.val.val.1)
    exact h.trans (by rw [hU.gauge, hV.gauge, add_zero])

theorem apply_add_of_eq {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y)
    {x y : X} {a b : Y} (h : T x = a) (h' : T y = b) : T (x + y) = a + b := by rw [map_add, h, h']

theorem radial_normal_full {S : ℝ} (hS : 0 < S) {α : ℝ≥0} {W : NeckC2HolderJet hS.le α} {c b : ℝ}
    (h : ∀ p : AngularCylinder S, values W.val.2.1 p = radialModeDeriv c b p.1.val) (right : Bool) :
    neckC2NormalTraceCLM hS α right W = (endSign right * radialModeDeriv c b (endSign right * S)) • circleConstantC1Jet α 1 := by
  refine circleC1Jet_ext_value _ _ fun θ => ?_
  have hv := h (cylinderEndpoint hS right, θ)
  rw [cylinderEndpoint_val] at hv
  cases right
  · change -(values W.val.2.1 (cylinderEndpoint hS false, θ)) = (endSign false * _) * 1
    rw [hv]
    simp only [endSign, Bool.false_eq_true, ite_false]
    ring
  · change values W.val.2.1 (cylinderEndpoint hS true, θ) = (endSign true * _) * 1
    rw [hv]
    simp only [endSign, ite_true]
    ring

theorem radial_normal_half {S : ℝ} (hS : 0 < S) {α : ℝ≥0} {W : neckAngularInvariantJetSubmodule hS.le α} {c b : ℝ}
    (h : ∀ p : AngularCylinder S, values W.val.val.2.1 p = radialModeDeriv c b p.1.val) (right : Bool) :
    neckHalfC1NormalTraceCLM hS α right W = (endSign right * radialModeDeriv c b (endSign right * S)) • halfNeumannOne α := by
  refine Subtype.ext (halfNormalReading_injective α (funext fun x => ?_))
  have hv := h (cylinderEndpoint hS right, (x.val : AddCircle (2 * Real.pi)))
  rw [cylinderEndpoint_val] at hv
  cases right
  · change -(values W.val.val.2.1 (cylinderEndpoint hS false, (x.val : AddCircle (2 * Real.pi)))) = (endSign false * _) * 1
    rw [hv]
    simp only [endSign, Bool.false_eq_true, ite_false]
    ring
  · change values W.val.val.2.1 (cylinderEndpoint hS true, (x.val : AddCircle (2 * Real.pi))) = (endSign true * _) * 1
    rw [hv]
    simp only [endSign, ite_true]
    ring

theorem half_value_add {S : ℝ} {hS : 0 ≤ S} {α : ℝ≥0} (W V : neckAngularInvariantJetSubmodule hS α) (q : AngularCylinder S) {a b : ℝ}
    (h : values W.val.val.1 q = a) (h' : values V.val.val.1 q = b) : values (W + V).val.val.1 q = a + b := by
  change values W.val.val.1 q + values V.val.val.1 q = _
  rw [h, h']

/-- The two forms of `|∂_φ|` agree: Fourier multiplier and Poisson normal derivative. -/
theorem meanZeroAbsDerivative_eq_poisson {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (f : CircleMeanZeroC2Jet α) :
    meanZeroAbsDerivativeCLM hα0 hα1 f = meanZeroPoissonNormalEquiv hα0 hα1 f :=
  Subtype.ext (nonconstantAbsDerivativeCLM_eq_poissonNormal_apply hα0 hα1 f.val)

set_option maxHeartbeats 1600000 in
/-- **Full neck.** `E` is the operator of lem:neckDN. -/
theorem neck_response_full (χ : ForceProfileCutoff) {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {S : ℝ} (hS : neckDNThreshold ≤ S) :
    ∃ E : (CircleMeanZeroC2Jet α × CircleMeanZeroC2Jet α) →L[ℝ] (CircleMeanZeroC1Jet α × CircleMeanZeroC1Jet α),
      ‖E‖ ≤ nonconstantDirichletErrorConstant * (1 + S) * Real.exp (-2 * S) ∧
      ∀ (c b : ℝ) (p : CircleMeanZeroC2Jet α × CircleMeanZeroC2Jet α), ∃ (U : NeckC2HolderJet (neckDN_pos hS).le α) (z : ℝ × ℝ),
        IsFullNeckHomogeneous χ (neckDN_pos hS) U z ∧
        (∀ right θ, values U.val.1 (cylinderEndpoint (neckDN_pos hS) right, θ) =
          radialMode c b (endSign right * S) + (endPart right p).val.val.1 θ) ∧
        (∀ right, neckC2NormalTraceCLM (neckDN_pos hS) α right U = (endSign right * radialModeDeriv c b (endSign right * S)) •
          circleConstantC1Jet α 1 + (meanZeroPoissonNormalEquiv hα0 hα1 (endPart right p) + endPart right (E p)).val) ∧
        ‖U‖ ≤ 12 * (|c| + (1 + S) * |b|) + nonconstantCompatibleBound χ α * ‖p‖ ∧ ‖z‖ ≤ 32 * Real.pi ^ 2 * Real.exp (-S) * ‖p‖ := by
  refine (neckDN_full χ hα0 hα1 hS).elim fun E h => ⟨E, h.1, fun c b p => ?_⟩
  refine (h.2 p).elim fun V h => h.elim fun z h => (exists_radial_neck (neckDN_pos hS) hα1.le χ c b).elim fun W w => ?_
  have h1 := h.1
  have h2 := h.2.1
  have h3 := h.2.2.1
  have h4 := h.2.2.2.1
  have h5 := h.2.2.2.2.1
  have h45 (right : Bool) : neckC2NormalTraceCLM (neckDN_pos hS) α right V =
      (meanZeroPoissonNormalEquiv hα0 hα1 (endPart right p) + endPart right (E p)).val := by
    cases right
    · exact h4.trans (congrArg (fun q : CircleMeanZeroC1Jet α => (q + (E p).1).val) (meanZeroAbsDerivative_eq_poisson hα0 hα1 p.1))
    · exact h5.trans (congrArg (fun q : CircleMeanZeroC1Jet α => (q + (E p).2).val) (meanZeroAbsDerivative_eq_poisson hα0 hα1 p.2))
  have h6 := h.2.2.2.2.2.1
  have h7 := h.2.2.2.2.2.2.1
  have w1 := w.1
  have w2 := w.2.1
  have w3 := w.2.2.1
  have w4 := w.2.2.2
  refine ⟨W + V, (0, 0) + z, w3.add h1, fun right θ => ?_, fun right => ?_, (norm_add_le _ _).trans (add_le_add w4 h6), ?_⟩
  · change values W.val.1 _ + values V.val.1 _ = _
    rw [w1, cylinderEndpoint_val]
    cases right
    · exact congrArg _ (h2 θ)
    · exact congrArg _ (h3 θ)
  · exact apply_add_of_eq _ (radial_normal_full (neckDN_pos hS) w2 right) (h45 right)
  · rw [show ((0, 0) : ℝ × ℝ) = 0 from rfl, zero_add]
    exact h7

set_option maxHeartbeats 1600000 in
/-- **Half neck.** -/
theorem neck_response_half (χ : ForceProfileCutoff) {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {S : ℝ} (hS : neckDNThreshold ≤ S) :
    ∃ E : (HalfMeanZeroC2Jet α × HalfMeanZeroC2Jet α) →L[ℝ] (HalfMeanZeroC1Jet α × HalfMeanZeroC1Jet α),
      ‖E‖ ≤ halfNeumannC2ExtensionConstant * (nonconstantDirichletErrorConstant * (1 + S) * Real.exp (-2 * S)) ∧
      ∀ (c b : ℝ) (p : HalfMeanZeroC2Jet α × HalfMeanZeroC2Jet α),
      ∃ (U : neckAngularInvariantJetSubmodule (neckDN_pos hS).le α) (z : ℝ),
        IsHalfNeckHomogeneous χ (neckDN_pos hS) U z ∧
        (∀ right (x : NeckHalfAngle), values U.val.val.1 (cylinderEndpoint (neckDN_pos hS) right, (x.val : AddCircle (2 * Real.pi))) =
          radialMode c b (endSign right * S) + (endPart right p).val.val.val.1 x) ∧
        (∀ right, neckHalfC1NormalTraceCLM (neckDN_pos hS) α right U = (endSign right * radialModeDeriv c b (endSign right * S)) •
          halfNeumannOne α + (halfMeanZeroAbsDerivativeEquiv hα0 hα1 (endPart right p) + endPart right (E p)).val) ∧
        ‖U‖ ≤ 12 * (|c| + (1 + S) * |b|) + nonconstantCompatibleBound χ α * (halfNeumannC2ExtensionConstant * ‖p‖) ∧
        |z| ≤ 16 * Real.pi ^ 2 * halfNeumannC2ExtensionConstant * Real.exp (-S) * ‖p‖ := by
  refine (neckDN_half χ hα0 hα1 hS).elim fun E h => ⟨E, h.1, fun c b p => ?_⟩
  refine (h.2 p).elim fun V h => h.elim fun z h => (exists_radial_half_neck (neckDN_pos hS) hα1.le χ c b).elim fun W w => ?_
  have h1 := h.1
  have h2 := h.2.1
  have h3 := h.2.2.1
  have h23 (right : Bool) (x : NeckHalfAngle) : values V.val.val.1 (cylinderEndpoint (neckDN_pos hS) right,
      (x.val : AddCircle (2 * Real.pi))) = (endPart right p).val.val.val.1 x := by
    cases right
    · exact h2 x
    · exact h3 x
  have h4 := h.2.2.2.1
  have h6 := h.2.2.2.2.1
  have h7 := h.2.2.2.2.2.1
  have w1 := w.1
  have w2 := w.2.1
  have w3 := w.2.2.1
  have w4 := w.2.2.2
  refine ⟨W + V, 0 + z, w3.add h1, fun right x => ?_, fun right => ?_, (norm_add_le _ _).trans (add_le_add w4 h6), ?_⟩
  · exact half_value_add W V _ (h' := h23 right x) ((w1 _).trans (congrArg (radialMode c b) (cylinderEndpoint_val (neckDN_pos hS) right)))
  · exact apply_add_of_eq _ (radial_normal_half (neckDN_pos hS) w2 right) ((h4 right).trans (congrArg
      (fun q : HalfMeanZeroC1Jet α => (q + endPart right (E p)).val) (halfMeanZeroPrincipalEndCLM_eq_absDerivative hα0 hα1 right p)))
  · exact (congrArg abs (zero_add z)).trans_le h7

/-- The radial fields attain every pair of constant end values, for `S` above the threshold, by exactly one pair of coefficients. -/
theorem existsUnique_radial_ends {S : ℝ} (hS : neckDNThreshold ≤ S) (l r : ℝ) :
    ∃! cb : ℝ × ℝ, radialMode cb.1 cb.2 (endSign false * S) = l ∧ radialMode cb.1 cb.2 (endSign true * S) = r := by
  have hz : zeroField S ≠ 0 := (zeroField_pos (neckDN_pos hS)).ne'
  have hs := neckDN_nonresonant hS
  have hodd : zeroField (-S) = -zeroField S := Real.tanh_neg S
  have heven : sharpField (-S) = sharpField S := by simp [sharpField, Real.tanh_neg]
  have e1 (c b : ℝ) : radialMode c b (endSign false * S) = -(c * zeroField S) + b * sharpField S := by
    simp only [radialMode, endSign, Bool.false_eq_true, ite_false, neg_one_mul, hodd, heven]
    ring
  have e2 (c b : ℝ) : radialMode c b (endSign true * S) = c * zeroField S + b * sharpField S := by
    simp only [radialMode, endSign, ite_true, one_mul]
  refine ⟨((r - l) / (2 * zeroField S), (r + l) / (2 * sharpField S)), ⟨?_, ?_⟩, ?_⟩
  · dsimp only
    rw [e1]
    field_simp
    ring
  · dsimp only
    rw [e2]
    field_simp
    ring
  · rintro ⟨c, b⟩ ⟨h1, h2⟩
    dsimp only at h1 h2
    rw [e1] at h1
    rw [e2] at h2
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [← h1, ← h2]
      field_simp
      ring
    · dsimp only
      rw [← h1, ← h2]
      field_simp
      ring


end Steklov.Realization.Analytic.Neck
