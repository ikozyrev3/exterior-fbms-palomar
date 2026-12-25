module

public import SteklovLean.Realization.Analytic.NeckResponse

@[expose] public section

/-! The homogeneous solutions on one neck, with heights and outgoing derivatives converted to the upward normal of the sheet:
the sign is `-1` at the lower end `-S` and `+1` at the upper end `S`. The radial values are `tanh S c ± (S tanh S - 1) c♯`. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set Interface
local instance localInstance_bafa5981_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem endSign_sq (r : Bool) : endSign r * endSign r = 1 := by cases r <;> norm_num [endSign]
theorem abs_endSign (r : Bool) : |endSign r| = 1 := by cases r <;> norm_num [endSign]

/-- The converted value of `c Z + c♯ Z♯` at an end. -/
theorem converted_radialMode (c b S : ℝ) (r : Bool) :
    endSign r * radialMode c b (endSign r * S) = Real.tanh S * c + endSign r * ((S * Real.tanh S - 1) * b) := by
  cases r
  · simp only [endSign, Bool.false_eq_true, ite_false, radialMode, sharpField, zeroField, neg_one_mul, Real.tanh_neg]
    ring
  · simp only [endSign, ite_true, radialMode, sharpField, zeroField, one_mul]
    ring

/-- The converted outgoing derivative of `c Z + c♯ Z♯` at an end, with `1 - tanh² S = sech² S`. -/
theorem converted_radialModeDeriv (c b S : ℝ) (r : Bool) :
    radialModeDeriv c b (endSign r * S) =
      (1 - Real.tanh S ^ 2) * c + endSign r * ((Real.tanh S + S * (1 - Real.tanh S ^ 2)) * b) := by
  cases r
  · simp only [endSign, Bool.false_eq_true, ite_false, radialModeDeriv, sharpDerivative, neckPotential, zeroField, neg_one_mul,
      Real.tanh_neg]
    ring
  · simp only [endSign, ite_true, radialModeDeriv, sharpDerivative, neckPotential, zeroField, one_mul]
    ring

section flip
variable {X Y T : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- The conversion of a pair of end data. -/
def endFlip (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : (X × X) →L[ℝ] (X × X) :=
  (-ContinuousLinearMap.fst ℝ X X).prod (ContinuousLinearMap.snd ℝ X X)

theorem endPart_flip (r : Bool) (p : X × X) : endPart r (endFlip X p) = endSign r • endPart r p := by
  cases r
  · exact (neg_one_smul ℝ p.1).symm
  · exact (one_smul ℝ p.2).symm

theorem norm_endFlip (p : X × X) : ‖endFlip X p‖ = ‖p‖ := by
  change max ‖-p.1‖ ‖p.2‖ = max ‖p.1‖ ‖p.2‖
  rw [norm_neg]

theorem norm_endPart_le (r : Bool) (p : X × X) : ‖endPart r p‖ ≤ ‖p‖ := by
  cases r
  · exact norm_fst_le p
  · exact norm_snd_le p

theorem converted_normal (K : Submodule ℝ T) (D : X ≃L[ℝ] K) (o : T) (r : Bool) (b : ℝ) (f : X × X) (e : K × K) {t : T}
    (h : t = (endSign r * b) • o + (D (endPart r (endFlip X f)) + endPart r e).val) :
    endSign r • t = b • o + (D (endPart r f) + endPart r (endFlip K e)).val := by
  have h1 : (D (endPart r (endFlip X f)) + endPart r e).val = endSign r • (D (endPart r f) + endPart r (endFlip K e)).val := by
    rw [endPart_flip, endPart_flip, map_smul, ← Submodule.coe_smul, smul_add, smul_smul, endSign_sq, one_smul]
  rw [h, h1, smul_add, smul_smul, smul_smul, ← mul_assoc, endSign_sq, one_mul, one_smul]

/-- `v` is a linear reading of the end data. -/
theorem converted_value (v : X →ₗ[ℝ] ℝ) (r : Bool) (m : ℝ) (f : X × X) {t : ℝ} (h : t = m + v (endPart r (endFlip X f))) :
    endSign r * t = endSign r * m + v (endPart r f) := by
  rw [h, endPart_flip, map_smul, smul_eq_mul, mul_add, ← mul_assoc, endSign_sq, one_mul]
end flip

set_option maxHeartbeats 1600000 in
/-- **Full neck, converted.** -/
theorem neck_converted_full (χ : ForceProfileCutoff) {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {S : ℝ} (hS : neckDNThreshold ≤ S) :
    ∃ E : (CircleMeanZeroC2Jet α × CircleMeanZeroC2Jet α) →L[ℝ] (CircleMeanZeroC1Jet α × CircleMeanZeroC1Jet α),
      (∀ f, ‖E f‖ ≤ nonconstantDirichletErrorConstant * (1 + S) * Real.exp (-2 * S) * ‖f‖) ∧
      ∀ (c b : ℝ) (f : CircleMeanZeroC2Jet α × CircleMeanZeroC2Jet α), ∃ (U : NeckC2HolderJet (neckDN_pos hS).le α) (z : ℝ × ℝ),
        IsFullNeckHomogeneous χ (neckDN_pos hS) U z ∧
        (∀ r θ, endSign r * values U.val.1 (cylinderEndpoint (neckDN_pos hS) r, θ) =
          endSign r * radialMode c b (endSign r * S) + (endPart r f).val.val.1 θ) ∧
        (∀ r, endSign r • neckC2NormalTraceCLM (neckDN_pos hS) α r U = radialModeDeriv c b (endSign r * S) •
          circleConstantC1Jet α 1 + (meanZeroPoissonNormalEquiv hα0 hα1 (endPart r f) + endPart r (E f)).val) ∧
        ‖U‖ ≤ 12 * (|c| + (1 + S) * |b|) + nonconstantCompatibleBound χ α * ‖f‖ ∧ ‖z‖ ≤ 32 * Real.pi ^ 2 * Real.exp (-S) * ‖f‖ := by
  refine (neck_response_full χ hα0 hα1 hS).elim fun E h => ⟨(endFlip _).comp (E.comp (endFlip _)), fun f => ?_, fun c b f => ?_⟩
  · refine (norm_endFlip (E (endFlip _ f))).trans_le ((E.le_of_opNorm_le h.1 _).trans_eq ?_)
    rw [norm_endFlip]
  · refine (h.2 c b (endFlip _ f)).elim fun U h => h.elim fun z h => ⟨U, z, h.1, fun r θ => ?_, fun r => ?_, ?_, ?_⟩
    · exact converted_value (X := CircleMeanZeroC2Jet α)
        { toFun := fun g => g.val.val.1 θ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } r _ f (h.2.1 r θ)
    · exact converted_normal (circleMeanZeroC1Submodule α) (meanZeroPoissonNormalEquiv hα0 hα1) (circleConstantC1Jet α 1) r _ f (E (endFlip _ f)) (h.2.2.1 r)
    · exact h.2.2.2.1.trans_eq (by rw [norm_endFlip])
    · exact h.2.2.2.2.trans_eq (by rw [norm_endFlip])

def halfMeanZeroValueReading (α : ℝ≥0) (x : NeckHalfAngle) : HalfMeanZeroC2Jet α →ₗ[ℝ] ℝ where
  toFun g := g.val.val.val.1 x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem converted_normal_half {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (r : Bool) (b : ℝ)
    (f : HalfMeanZeroC2Jet α × HalfMeanZeroC2Jet α) (e : HalfMeanZeroC1Jet α × HalfMeanZeroC1Jet α) {t : HalfNeumannC1Jet α}
    (h : t = (endSign r * b) • halfNeumannOne α + (halfMeanZeroAbsDerivativeEquiv hα0 hα1 (endPart r (endFlip _ f)) + endPart r e).val) :
    endSign r • t = b • halfNeumannOne α + (halfMeanZeroAbsDerivativeEquiv hα0 hα1 (endPart r f) + endPart r (endFlip _ e)).val :=
  converted_normal (halfMeanZeroC1Submodule α) (halfMeanZeroAbsDerivativeEquiv hα0 hα1) (halfNeumannOne α) r b f e h

set_option maxHeartbeats 1600000 in
/-- **Half neck, converted.** -/
theorem neck_converted_half (χ : ForceProfileCutoff) {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {S : ℝ} (hS : neckDNThreshold ≤ S) :
    ∃ E : (HalfMeanZeroC2Jet α × HalfMeanZeroC2Jet α) →L[ℝ] (HalfMeanZeroC1Jet α × HalfMeanZeroC1Jet α),
      (∀ f, ‖E f‖ ≤ halfNeumannC2ExtensionConstant * (nonconstantDirichletErrorConstant * (1 + S) * Real.exp (-2 * S)) * ‖f‖) ∧
      ∀ (c b : ℝ) (f : HalfMeanZeroC2Jet α × HalfMeanZeroC2Jet α),
      ∃ (U : neckAngularInvariantJetSubmodule (neckDN_pos hS).le α) (z : ℝ),
        IsHalfNeckHomogeneous χ (neckDN_pos hS) U z ∧
        (∀ r (x : NeckHalfAngle), endSign r * values U.val.val.1 (cylinderEndpoint (neckDN_pos hS) r, (x.val : AddCircle (2 * Real.pi))) =
          endSign r * radialMode c b (endSign r * S) + (endPart r f).val.val.val.1 x) ∧
        (∀ r, endSign r • neckHalfC1NormalTraceCLM (neckDN_pos hS) α r U = radialModeDeriv c b (endSign r * S) •
          halfNeumannOne α + (halfMeanZeroAbsDerivativeEquiv hα0 hα1 (endPart r f) + endPart r (E f)).val) ∧
        ‖U‖ ≤ 12 * (|c| + (1 + S) * |b|) + nonconstantCompatibleBound χ α * (halfNeumannC2ExtensionConstant * ‖f‖) ∧
        |z| ≤ 16 * Real.pi ^ 2 * halfNeumannC2ExtensionConstant * Real.exp (-S) * ‖f‖ := by
  refine (neck_response_half χ hα0 hα1 hS).elim fun E h => ⟨(endFlip _).comp (E.comp (endFlip _)), fun f => ?_, fun c b f => ?_⟩
  · refine (norm_endFlip (E (endFlip _ f))).trans_le ((E.le_of_opNorm_le h.1 _).trans_eq ?_)
    rw [norm_endFlip]
  · refine (h.2 c b (endFlip _ f)).elim fun U h => h.elim fun z h => ⟨U, z, h.1, fun r x => ?_, fun r => ?_, ?_, ?_⟩
    · exact converted_value (halfMeanZeroValueReading α x) r _ f (h.2.1 r x)
    · exact converted_normal_half hα0 hα1 r _ f _ (h.2.2.1 r)
    · exact h.2.2.2.1.trans_eq (congrArg (fun n : ℝ => 12 * (|c| + (1 + S) * |b|) +
        nonconstantCompatibleBound χ α * (halfNeumannC2ExtensionConstant * n)) (norm_endFlip (X := HalfMeanZeroC2Jet α) f))
    · exact h.2.2.2.2.trans_eq (congrArg (fun n : ℝ => 16 * Real.pi ^ 2 * halfNeumannC2ExtensionConstant *
        Real.exp (-S) * n) (norm_endFlip (X := HalfMeanZeroC2Jet α) f))


end Steklov.Realization.Analytic.Neck
