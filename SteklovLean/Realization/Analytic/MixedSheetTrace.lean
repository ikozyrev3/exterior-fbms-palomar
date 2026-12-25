module

public import Mathlib
public import SteklovLean.Realization.Analytic.CanonicalHalfPreconditionedNormal
public import SteklovLean.Realization.Analytic.DoublingLiftCollected
public import SteklovLean.Realization.Analytic.HalfCutNeumannTraces
public import SteklovLean.Realization.Analytic.HalfSheetAssembly
public import SteklovLean.Realization.Analytic.NeckHalfC2MeanProjection
public import SteklovLean.Realization.Analytic.ReferenceTraceMeanAdapter
public import SteklovLean.Realization.Analytic.SheetTraceProblemFamily

@[expose] public section

/-! The trace problem of lem:sheet for a sheet with full holes (indices `κF`) and half holes (indices `κH`). -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_1271e316_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- One-sided radial differentiability at the point of angle `φ` of the cut of radius `R` around `(t1, θ1)`. -/
def RayDifferentiable (d t1 θ1 R : ℝ) (φ : AddCircle (2 * Real.pi)) (u : ℝ × ℝ → ℝ) : Prop :=
  DifferentiableWithinAt ℝ (fun r => u (filledPhysicalRadialCurve (filledDoublingScale d t1) (t1, θ1) φ r)) (Ici R) R

/-- The scaled metric conormal derivative at that point. -/
def rayConormal (d t1 θ1 R : ℝ) (φ : AddCircle (2 * Real.pi)) (u : ℝ × ℝ → ℝ) : ℝ :=
  filledPhysicalCutScaledConormalTrace d (filledDoublingScale d t1) (t1, θ1) φ R u

section
variable {d t1 θ1 R : ℝ} {φ : AddCircle (2 * Real.pi)}

theorem rayConormal_combination {c : ℝ} (u v w : ℝ × ℝ → ℝ) (hu : RayDifferentiable d t1 θ1 R φ u)
    (hv : RayDifferentiable d t1 θ1 R φ v)
    (hw : ∀ᶠ r in 𝓝[Ici R] R, w (filledPhysicalRadialCurve (filledDoublingScale d t1) (t1, θ1) φ r) =
      c * u (filledPhysicalRadialCurve (filledDoublingScale d t1) (t1, θ1) φ r) +
        v (filledPhysicalRadialCurve (filledDoublingScale d t1) (t1, θ1) φ r)) :
    rayConormal d t1 θ1 R φ w = c * rayConormal d t1 θ1 R φ u + rayConormal d t1 θ1 R φ v := by
  unfold rayConormal filledPhysicalCutScaledConormalTrace
  have h := (((hu.hasDerivWithinAt.const_mul c).add hv.hasDerivWithinAt).congr_of_eventuallyEq hw
    (hw.self_of_nhdsWithin (mem_Ici.mpr le_rfl))).derivWithin (uniqueDiffWithinAt_Ici R)
  refine (congrArg (_ * ·) h).trans ?_
  ring

theorem rayConormal_sum {ι : Type*} (s : Finset ι) (b : ι → ℝ) (u : ι → ℝ × ℝ → ℝ)
    (hu : ∀ i, RayDifferentiable d t1 θ1 R φ (u i)) :
    RayDifferentiable d t1 θ1 R φ (fun q => ∑ i ∈ s, b i * u i q) ∧
      rayConormal d t1 θ1 R φ (fun q => ∑ i ∈ s, b i * u i q) = ∑ i ∈ s, b i * rayConormal d t1 θ1 R φ (u i) := by
  have h0 : HasDerivWithinAt (fun r => ∑ i ∈ s, b i * u i (filledPhysicalRadialCurve (filledDoublingScale d t1) (t1, θ1) φ r))
      (∑ i ∈ s, b i * derivWithin (fun r => u i (filledPhysicalRadialCurve (filledDoublingScale d t1) (t1, θ1) φ r))
        (Ici R) R) (Ici R) R := HasDerivWithinAt.fun_sum fun i _ => (hu i).hasDerivWithinAt.const_mul (b i)
  refine ⟨h0.differentiableWithinAt, ?_⟩
  unfold rayConormal filledPhysicalCutScaledConormalTrace
  refine (congrArg (_ * ·) (h0.derivWithin (uniqueDiffWithinAt_Ici R))).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem rayConormal_superposition {ι : Type*} [Fintype ι] (b : ι → ℝ) (p e : ι → ℝ × ℝ → ℝ)
    (hp : ∀ i, RayDifferentiable d t1 θ1 R φ (p i)) (he : ∀ i, RayDifferentiable d t1 θ1 R φ (e i)) :
    rayConormal d t1 θ1 R φ (fun q => ∑ i, b i * p i q + ∑ i, e i q) =
      ∑ i, b i * rayConormal d t1 θ1 R φ (p i) + ∑ i, rayConormal d t1 θ1 R φ (e i) := by
  have h1 := rayConormal_sum Finset.univ b p hp
  have h2 := rayConormal_sum Finset.univ (fun _ => 1) e he
  simp only [one_mul] at h2
  rw [rayConormal_combination (c := 1) _ _ _ h1.1 h2.1 (Filter.Eventually.of_forall fun r => by rw [one_mul]), one_mul, h1.2, h2.2]

end

/-- Projection to the zero-mean part on the circle. -/
def circleC2MeanZeroProjectionCLM {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) : CircleC2Jet α →L[ℝ] CircleMeanZeroC2Jet α :=
  (ContinuousLinearMap.id ℝ (CircleC2Jet α) - (circleC2MeanCLM α).smulRight (circleC2ModeJet hα1 0 false)).codRestrict
    (circleMeanZeroC2Submodule α) fun f => (circleC2MeanZeroPart hα1 f).property

theorem norm_circleC2MeanZeroProjectionCLM_le {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) : ‖circleC2MeanZeroProjectionCLM hα1‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (norm_circleC2MeanZeroPart_le hα1)

theorem circleC2MeanZeroProjection_value {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (f : CircleC2Jet α) (θ : AddCircle (2 * Real.pi)) :
    f.val.1 θ = circleC2MeanCLM α f + (circleC2MeanZeroProjectionCLM hα1 f).val.val.1 θ := by
  have h1 : (circleC2ModeJet hα1 0 false).val.1 θ = 1 := by
    change realAngularMode (2 * Real.pi) false (0 : ℤ) θ = 1
    simp only [realAngularMode, Bool.false_eq_true, ite_false, circleCosine, fourier_zero, Complex.one_re]
  change f.val.1 θ = circleC2MeanCLM α f + (f.val.1 θ - circleC2MeanCLM α f * (circleC2ModeJet hα1 0 false).val.1 θ)
  rw [h1]
  ring

def circleValueReading (α : ℝ≥0) : CircleC2Jet α →ₗ[ℝ] (AddCircle (2 * Real.pi) → ℝ) where
  toFun V := fun θ => V.val.1 θ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def circleNormalReading (α : ℝ≥0) : CircleC1Jet α →ₗ[ℝ] (AddCircle (2 * Real.pi) → ℝ) where
  toFun W := fun θ => values W.val.1 θ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The principal part of the derivative trace at a full cut. -/
def fullDataPrincipalNormalCLM {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) : CircleMeanZeroC2Jet α →L[ℝ] CircleC1Jet α :=
  (poissonNormalHolderCLM hα hα1).comp (circleMeanZeroC2Submodule α).subtypeL

section families
variable (κF κH : Type) (α : ℝ≥0)

/-- Trace spaces at the cuts: value traces, derivative traces, zero-mean data, points. -/
def MixV : κF ⊕ κH → Type
  | .inl _ => CircleC2Jet α
  | .inr _ => HalfNeumannC2Jet α
def MixW : κF ⊕ κH → Type
  | .inl _ => CircleC1Jet α
  | .inr _ => HalfIntervalC1Jet α
def MixX : κF ⊕ κH → Type
  | .inl _ => CircleMeanZeroC2Jet α
  | .inr _ => HalfMeanZeroC2Jet α
def MixA : κF ⊕ κH → Type
  | .inl _ => AddCircle (2 * Real.pi)
  | .inr _ => NeckHalfAngle

instance : ∀ j, NormedAddCommGroup (MixV κF κH α j)
  | .inl _ => inferInstanceAs (NormedAddCommGroup (CircleC2Jet α))
  | .inr _ => inferInstanceAs (NormedAddCommGroup (HalfNeumannC2Jet α))
instance : ∀ j, NormedSpace ℝ (MixV κF κH α j)
  | .inl _ => inferInstanceAs (NormedSpace ℝ (CircleC2Jet α))
  | .inr _ => inferInstanceAs (NormedSpace ℝ (HalfNeumannC2Jet α))
instance : ∀ j, NormedAddCommGroup (MixW κF κH α j)
  | .inl _ => inferInstanceAs (NormedAddCommGroup (CircleC1Jet α))
  | .inr _ => inferInstanceAs (NormedAddCommGroup (HalfIntervalC1Jet α))
instance : ∀ j, NormedSpace ℝ (MixW κF κH α j)
  | .inl _ => inferInstanceAs (NormedSpace ℝ (CircleC1Jet α))
  | .inr _ => inferInstanceAs (NormedSpace ℝ (HalfIntervalC1Jet α))
instance : ∀ j, NormedAddCommGroup (MixX κF κH α j)
  | .inl _ => inferInstanceAs (NormedAddCommGroup (CircleMeanZeroC2Jet α))
  | .inr _ => inferInstanceAs (NormedAddCommGroup (HalfMeanZeroC2Jet α))
instance : ∀ j, NormedSpace ℝ (MixX κF κH α j)
  | .inl _ => inferInstanceAs (NormedSpace ℝ (CircleMeanZeroC2Jet α))
  | .inr _ => inferInstanceAs (NormedSpace ℝ (HalfMeanZeroC2Jet α))
instance : ∀ j, CompleteSpace (MixX κF κH α j)
  | .inl _ => inferInstanceAs (CompleteSpace (CircleMeanZeroC2Jet α))
  | .inr _ => inferInstanceAs (CompleteSpace (HalfMeanZeroC2Jet α))

variable {κF κH}

def mixArg : ∀ j : κF ⊕ κH, MixA κF κH j → AddCircle (2 * Real.pi)
  | .inl _ => fun θ => θ
  | .inr _ => fun x => ((show NeckHalfAngle from x).val : AddCircle (2 * Real.pi))
def mixV : ∀ j, MixV κF κH α j →ₗ[ℝ] (MixA κF κH j → ℝ)
  | .inl _ => circleValueReading α
  | .inr _ => halfValueReading α
def mixW : ∀ j, MixW κF κH α j →ₗ[ℝ] (MixA κF κH j → ℝ)
  | .inl _ => circleNormalReading α
  | .inr _ => halfNormalReading α
def mixX : ∀ j, MixX κF κH α j →ₗ[ℝ] (MixA κF κH j → ℝ)
  | .inl _ => (circleValueReading α).comp (circleMeanZeroC2Submodule α).subtype
  | .inr _ => (halfValueReading α).comp (halfMeanZeroC2Submodule α).subtype
def mixMean : ∀ j, MixV κF κH α j →L[ℝ] ℝ
  | .inl _ => circleC2MeanCLM α
  | .inr _ => halfNeumannC2MeanCLM α
variable {α}
def mixPr (hα1 : (α : ℝ) ≤ 1) : ∀ j, MixV κF κH α j →L[ℝ] MixX κF κH α j
  | .inl _ => circleC2MeanZeroProjectionCLM hα1
  | .inr _ => halfC2MeanZeroProjectionCLM α
def mixP (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) : ∀ j, MixX κF κH α j →L[ℝ] MixW κF κH α j
  | .inl _ => fullDataPrincipalNormalCLM hα hα1
  | .inr _ => halfDataPrincipalNormalCLM hα hα1
def mixOne : ∀ j, MixW κF κH α j
  | .inl _ => circleConstantC1Jet α 1
  | .inr _ => halfOneC1Jet α

theorem mixV_injective : ∀ j : κF ⊕ κH, Function.Injective (mixV α j)
  | .inl _ => fun _ _ h => circleC2Jet_ext_value _ _ fun x => congrFun h x
  | .inr _ => halfValueReading_injective α
theorem mixW_injective : ∀ j : κF ⊕ κH, Function.Injective (mixW α j)
  | .inl _ => fun _ _ h => circleC1Jet_ext_value _ _ fun x => congrFun h x
  | .inr _ => halfNormalReading_injective α
theorem norm_mixMean_le : ∀ j : κF ⊕ κH, ‖mixMean α j‖ ≤ 1
  | .inl _ => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f =>
      (norm_circleC2MeanCLM_apply_le α f).trans_eq (one_mul _).symm
  | .inr _ => norm_halfNeumannC2MeanCLM_le α
theorem norm_mixPr_le (hα1 : (α : ℝ) ≤ 1) : ∀ j : κF ⊕ κH, ‖mixPr hα1 j‖ ≤ 2
  | .inl _ => norm_circleC2MeanZeroProjectionCLM_le hα1
  | .inr _ => norm_halfC2MeanZeroProjectionCLM_le α
theorem mix_split (hα1 : (α : ℝ) ≤ 1) : ∀ (j : κF ⊕ κH) (f : MixV κF κH α j) (x : MixA κF κH j),
    mixV α j f x = mixMean α j f + mixX α j (mixPr hα1 j f) x
  | .inl _ => fun f x => circleC2MeanZeroProjection_value hα1 f x
  | .inr _ => fun f x => (add_sub_cancel (halfNeumannC2MeanCLM α f) _).symm
theorem norm_mixOne_le : ∀ j : κF ⊕ κH, ‖(mixOne j : MixW κF κH α j)‖ ≤ 1
  | .inl _ => (norm_circleConstantC1Jet_le α 1).trans_eq abs_one
  | .inr _ => norm_halfOneC1Jet_le α
theorem mixOne_value : ∀ (j : κF ⊕ κH) (x : MixA κF κH j), mixW α j (mixOne j) x = 1
  | .inl _ => fun _ => rfl
  | .inr _ => fun _ => rfl

/-- The bound for the principal parts at both kinds of cuts. -/
def mixPConstant (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) : ℝ :=
  ‖fullDataPrincipalNormalCLM hα hα1‖ + ‖halfDataPrincipalNormalCLM hα hα1‖
theorem mixPConstant_nonneg (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) : 0 ≤ mixPConstant hα hα1 :=
  add_nonneg (ContinuousLinearMap.opNorm_nonneg _) (ContinuousLinearMap.opNorm_nonneg _)
theorem norm_mixP_le (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) : ∀ j : κF ⊕ κH, ‖mixP hα hα1 j‖ ≤ mixPConstant hα hα1
  | .inl _ => le_add_of_nonneg_right (ContinuousLinearMap.opNorm_nonneg _)
  | .inr _ => le_add_of_nonneg_left (ContinuousLinearMap.opNorm_nonneg _)

/-- The height and the angle of the centres, and the lifts from both kinds of cuts. -/
def mixHeight (d : ℝ) (τ : κF → ℝ) : κF ⊕ κH → ℝ := Sum.elim τ fun _ => filledDoublingA d
def mixAngle (θF : κF → ℝ) (θH : κH → ℝ) : κF ⊕ κH → ℝ := Sum.elim θF θH
def mixLift (EF : κF → CircleMeanZeroC2Jet α → ℝ × ℝ → ℝ) (EH : κH → HalfMeanZeroC2Jet α → ℝ × ℝ → ℝ) :
    ∀ i : κF ⊕ κH, MixX κF κH α i → ℝ × ℝ → ℝ
  | .inl i => EF i
  | .inr i => EH i

section own
variable [DecidableEq κF] [DecidableEq κH]
def mixOwn : ∀ i j : κF ⊕ κH, MixX κF κH α i → MixA κF κH j → ℝ
  | .inl i, .inl j => fun f x => if i = j then (show CircleMeanZeroC2Jet α from f).val.val.1 x else 0
  | .inl _, .inr _ => fun _ _ => 0
  | .inr _, .inl _ => fun _ _ => 0
  | .inr i, .inr j => fun f x => if i = j then (show HalfMeanZeroC2Jet α from f).val.val.val.1 x else 0
def mixOwnN (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) : ∀ i j : κF ⊕ κH, MixX κF κH α i → MixA κF κH j → ℝ
  | .inl i, .inl j => fun f x => if i = j then values (fullDataPrincipalNormalCLM hα hα1 f).val.1 x else 0
  | .inl _, .inr _ => fun _ _ => 0
  | .inr _, .inl _ => fun _ _ => 0
  | .inr i, .inr j => fun f x => if i = j then (halfDataPrincipalNormalCLM hα hα1 f).val.1 x else 0

theorem mixOwn_self : ∀ (j : κF ⊕ κH) (f : MixX κF κH α j) (x), mixOwn j j f x = mixX α j f x
  | .inl _ => fun _ _ => if_pos rfl
  | .inr _ => fun _ _ => if_pos rfl
theorem mixOwn_ne : ∀ i j : κF ⊕ κH, i ≠ j → ∀ (f : MixX κF κH α i) x, mixOwn i j f x = 0
  | .inl _, .inl _ => fun h _ _ => if_neg fun e => h (congrArg _ e)
  | .inl _, .inr _ => fun _ _ _ => rfl
  | .inr _, .inl _ => fun _ _ _ => rfl
  | .inr _, .inr _ => fun h _ _ => if_neg fun e => h (congrArg _ e)
theorem mixOwnN_self (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) : ∀ (j : κF ⊕ κH) (f : MixX κF κH α j) (x),
    mixOwnN hα hα1 j j f x = mixW α j (mixP hα hα1 j f) x
  | .inl _ => fun _ _ => if_pos rfl
  | .inr _ => fun _ _ => if_pos rfl
theorem mixOwnN_ne (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) : ∀ i j : κF ⊕ κH, i ≠ j → ∀ (f : MixX κF κH α i) x,
    mixOwnN hα hα1 i j f x = 0
  | .inl _, .inl _ => fun h _ _ => if_neg fun e => h (congrArg _ e)
  | .inl _, .inr _ => fun _ _ _ => rfl
  | .inr _, .inl _ => fun _ _ _ => rfl
  | .inr _, .inr _ => fun h _ _ => if_neg fun e => h (congrArg _ e)
end own

end families

/-- The traces of a field at a cut of either kind, with values in the trace spaces. -/
def MixTraces {κF κH : Type} (α : ℝ≥0) (d R : ℝ) (τ θF : κF → ℝ) (θH : κH → ℝ) (j : κF ⊕ κH) (u : ℝ × ℝ → ℝ)
    (v w : MixA κF κH j → ℝ) (M : ℝ) : Prop :=
  (∃ F : MixV κF κH α j, ‖F‖ ≤ M ∧ ∀ x, u (filledPhysicalRadialCurve (filledDoublingScale d (mixHeight d τ j))
    (mixHeight d τ j, mixAngle θF θH j) (mixArg j x) R) = v x + mixV α j F x) ∧
  ∃ N : MixW κF κH α j, ‖N‖ ≤ M ∧ ∀ x, rayConormal d (mixHeight d τ j) (mixAngle θF θH j) R (mixArg j x) u =
    w x + mixW α j N x

theorem FullCutTraces.mix {κF κH : Type} {α : ℝ≥0} {d R M : ℝ} {τ θF : κF → ℝ} {θH : κH → ℝ} {j : κF} {u : ℝ × ℝ → ℝ}
    {v w : AddCircle (2 * Real.pi) → ℝ} (h : FullCutTraces α d (τ j) (θF j) R u v w M) :
    MixTraces α d R τ θF θH (.inl j) u v w M :=
  h.elim fun V h => h.elim fun W h => ⟨⟨V, (le_add_of_nonneg_right (norm_nonneg W)).trans h.1, fun x => (h.2 x).1⟩,
    ⟨W, (le_add_of_nonneg_left (norm_nonneg V)).trans h.1, fun x => (h.2 x).2⟩⟩

theorem HalfCutNeumannTraces.mix {κF κH : Type} {α : ℝ≥0} {d R M : ℝ} {τ θF : κF → ℝ} {θH : κH → ℝ} {j : κH}
    {u : ℝ × ℝ → ℝ} {v w : NeckHalfAngle → ℝ} (h : HalfCutNeumannTraces α d (filledDoublingA d) (θH j) R u v w M) :
    MixTraces α d R τ θF θH (.inr j) u v w M :=
  ⟨h.value.elim fun V h => ⟨V, h⟩, h.normal.elim fun W h => ⟨W, h⟩⟩

/-- **The trace problem of lem:sheet for sheets with full and half holes.** -/
theorem mixed_sheet_trace_problem {κF κH : Type} [Fintype κF] [Fintype κH] [DecidableEq κF] [DecidableEq κH] {α : ℝ≥0}
    (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {d R : ℝ} (τ θF : κF → ℝ) (θH : κH → ℝ) (p : κF ⊕ κH → ℝ × ℝ → ℝ)
    (EF : κF → CircleMeanZeroC2Jet α → ℝ × ℝ → ℝ) (EH : κH → HalfMeanZeroC2Jet α → ℝ × ℝ → ℝ) (g : κF ⊕ κH → κF ⊕ κH → ℝ)
    {ε C : ℝ} (hε : 0 ≤ ε) (hC : 1 ≤ C)
    (hp : ∀ i j, MixTraces α d R τ θF θH j (p i) (fun _ => g j i) (fun _ => if i = j then -1 else 0) ε)
    (hE : ∀ i j (f : MixX κF κH α i), MixTraces α d R τ θF θH j (mixLift EF EH i f) (mixOwn i j f) (mixOwnN hα hα1 i j f)
      (ε * ‖f‖))
    (hpd : ∀ i j x, RayDifferentiable d (mixHeight d τ j) (mixAngle θF θH j) R (mixArg j x) (p i))
    (hEd : ∀ i j (f : MixX κF κH α i) x, RayDifferentiable d (mixHeight d τ j) (mixAngle θF θH j) R (mixArg j x)
      (mixLift EF EH i f))
    (hlinF : ∀ i, IsLinearOnSheet (filledDoublingA d) (EF i)) (hlinH : ∀ i, IsLinearOnSheet (filledDoublingA d) (EH i))
    (hmem : ∀ j x, ∀ᶠ r in 𝓝[Ici R] R, filledDoublingA d ≤ (filledPhysicalRadialCurve
      (filledDoublingScale d (mixHeight d τ j)) (mixHeight d τ j, mixAngle θF θH j) (mixArg j x) r).1)
    (G : (κF ⊕ κH → ℝ) ≃L[ℝ] (κF ⊕ κH → ℝ)) (hG : ∀ b j, G b j = ∑ i, g j i * b i) (hGinv : ∀ m, ‖G.symm m‖ ≤ C * ‖m‖)
    (hsmall : C * (4 * (Fintype.card (κF ⊕ κH) * ε)) ≤ 1 / 2) (Y : ∀ j, MixV κF κH α j) :
    ∃ (b : κF ⊕ κH → ℝ) (f : ∀ i, MixX κF κH α i) (N : ∀ j, MixW κF κH α j),
      (∀ j x, (∑ i, b i * p i (filledPhysicalRadialCurve (filledDoublingScale d (mixHeight d τ j))
          (mixHeight d τ j, mixAngle θF θH j) (mixArg j x) R) +
        ∑ i, mixLift EF EH i (f i) (filledPhysicalRadialCurve (filledDoublingScale d (mixHeight d τ j))
          (mixHeight d τ j, mixAngle θF θH j) (mixArg j x) R)) = mixV α j (Y j) x) ∧
      (∀ j x, rayConormal d (mixHeight d τ j) (mixAngle θF θH j) R (mixArg j x)
          (fun q => ∑ i, b i * p i q + ∑ i, mixLift EF EH i (f i) q) =
        -(G.symm (fun j => mixMean α j (Y j)) j) + mixW α j (mixP hα hα1 j (mixPr hα1.le j (Y j))) x + mixW α j (N j) x) ∧
      ‖b‖ ≤ 4 * C * ‖Y‖ ∧ ‖f‖ ≤ 4 * C * ‖Y‖ ∧
      ‖N‖ ≤ 16 * C * ((1 + mixPConstant hα hα1) * C + 1) * (Fintype.card (κF ⊕ κH) * ε) * ‖Y‖ := by
  have hlin (i : κF ⊕ κH) (c : ℝ) (f f' : MixX κF κH α i) (q : ℝ × ℝ) (hq : filledDoublingA d ≤ q.1) :
      mixLift EF EH i (c • f + f') q = c * mixLift EF EH i f q + mixLift EF EH i f' q := by
    cases i with
    | inl i => exact hlinF i c f f' q.1 q.2 hq
    | inr i => exact hlinH i c f f' q.1 q.2 hq
  have habs := abstract_sheet_problem_family (mixV α) (mixW α) (mixX α) (mixMean α) (mixPr hα1.le) mixV_injective
    mixW_injective norm_mixMean_le (norm_mixPr_le hα1.le) (mix_split hα1.le) mixOne norm_mixOne_le mixOne_value
    (mixP hα hα1) hε hC (mixPConstant_nonneg hα hα1) (norm_mixP_le hα hα1) g
    (fun i j x => p i (filledPhysicalRadialCurve (filledDoublingScale d (mixHeight d τ j))
      (mixHeight d τ j, mixAngle θF θH j) (mixArg j x) R))
    (fun i j x => rayConormal d (mixHeight d τ j) (mixAngle θF θH j) R (mixArg j x) (p i))
    (fun i j f x => mixLift EF EH i f (filledPhysicalRadialCurve (filledDoublingScale d (mixHeight d τ j))
      (mixHeight d τ j, mixAngle θF θH j) (mixArg j x) R))
    (fun i j f x => rayConormal d (mixHeight d τ j) (mixAngle θF θH j) R (mixArg j x) (mixLift EF EH i f))
    mixOwn (mixOwnN hα hα1) mixOwn_self mixOwn_ne (mixOwnN_self hα hα1) (mixOwnN_ne hα hα1)
    (fun i j => (hp i j).1) (fun i j => (hp i j).2) (fun i j f => (hE i j f).1) (fun i j f => (hE i j f).2)
    (fun i j c f f' x => hlin i c f f' _ ((hmem j x).self_of_nhdsWithin (mem_Ici.mpr le_rfl)))
    (fun i j c f f' x => rayConormal_combination (c := c) (mixLift EF EH i f) (mixLift EF EH i f')
      (mixLift EF EH i (c • f + f')) (hEd i j f x) (hEd i j f' x) ((hmem j x).mono fun r hr => hlin i c f f' _ hr))
    G hG hGinv hsmall Y
  refine habs.elim fun b h => h.elim fun f h => h.elim fun N h => ⟨b, f, N, h.1, fun j x => ?_, h.2.2⟩
  exact (rayConormal_superposition b p (fun i => mixLift EF EH i (f i)) (fun i => hpd i j x) (fun i => hEd i j (f i) x)).trans
    (h.2.1 j x)


end Steklov.Realization.Analytic
