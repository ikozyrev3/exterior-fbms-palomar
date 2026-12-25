module

public import SteklovLean.Realization.Analytic.DoublingHalfCutTraces
public import SteklovLean.Realization.Analytic.LogPoleRegularTrace

@[expose] public section

/-! For (eq:monopole): the traces of a `C^{2,α}` field of the filled sheet on the cut of radius `S` around a full centre are
its value at the centre and zero, up to `O(S)` times the norm of the field. -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_83d7a800_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Values of a jet at two points of the sheet. -/
theorem abs_filledC2HolderJet_sub_le {a : ℝ} {α : ℝ≥0} (U : FilledC2HolderJet a α) (s t : Ici a) (y y1 : ℝ) :
    |values (U.val 0) (s, (y : AddCircle (2 * Real.pi))) - values (U.val 0) (t, (y1 : AddCircle (2 * Real.pi)))| ≤
      ‖U‖ * |s.val - t.val| + ‖U‖ * |y - y1| := by
  have h1 := (convex_Ici a).norm_image_sub_le_of_norm_hasDerivWithin_le (C := ‖U‖)
    (f := fun x => values (U.val 0) (halfLineRetraction a x, (y : AddCircle (2 * Real.pi))))
    (f' := fun x => values (U.val 1) (halfLineRetraction a x, (y : AddCircle (2 * Real.pi))))
    (fun x hx => by
      have h := filledC2HolderJet_radial_derivative U 0 ⟨x, hx⟩ (y : AddCircle (2 * Real.pi))
      have hx' : halfLineRetraction a x = (⟨x, hx⟩ : Ici a) := Subtype.ext (halfLineRetraction_eq hx)
      change HasDerivWithinAt _ (values (U.val 1) (halfLineRetraction a x, _)) _ _
      rw [hx']
      exact h)
    (fun x _ => abs_filledC2HolderJet_values_le U 1 _) t.property s.property
  have hs : halfLineRetraction a s.val = s := Subtype.ext (halfLineRetraction_eq s.property)
  have ht : halfLineRetraction a t.val = t := Subtype.ext (halfLineRetraction_eq t.property)
  simp only [hs, ht, Real.norm_eq_abs] at h1
  have h2 := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := ‖U‖) (s := (univ : Set ℝ))
    (f := fun x : ℝ => values (U.val 0) (t, (x : AddCircle (2 * Real.pi))))
    (f' := fun x : ℝ => values (U.val 2) (t, (x : AddCircle (2 * Real.pi))))
    (fun x _ => (filledC2HolderJet_angular_derivative U 0 t x).hasDerivWithinAt)
    (fun x _ => abs_filledC2HolderJet_values_le U 2 _) (mem_univ y1) (mem_univ y)
  simp only [Real.norm_eq_abs] at h2
  exact (abs_sub_le _ (values (U.val 0) (t, (y : AddCircle (2 * Real.pi)))) _).trans (add_le_add h1 h2)

/-- The scaled norm of a jet minus its value at the centre, on the disk of radius `S`. -/
theorem filledPhysicalScaledPatch_sub_centre_le (d : ℝ) {k S : ℝ} (hk : 0 < k) (hklo : 1 / 2 ≤ k) (hS : 0 ≤ S) (hS1 : S ≤ 1)
    (t : Ici (filledDoublingA d)) (θ1 : ℝ) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (E : FilledC2HolderJet (filledDoublingA d) α) :
    filledPhysicalScaledPatchC2Norm d hk (t.val, θ1) S
        {w : filledDoublingComplexEndDomain d k (t.val, θ1) | ‖w.val‖ ≤ S}
        (E - filledCylinderConstantC2Jet (filledDoublingA d) α (values (E.val 0) (t, (θ1 : AddCircle (2 * Real.pi))))) ≤
      84480 * (S * ‖E‖) := by
  set K := values (E.val 0) (t, (θ1 : AddCircle (2 * Real.pi))) with hK
  set Z := {w : filledDoublingComplexEndDomain d k (t.val, θ1) | ‖w.val‖ ≤ S} with hZ
  set E' := E - filledCylinderConstantC2Jet (filledDoublingA d) α K with hE'
  have hn := norm_nonneg E
  have hKn : |K| ≤ ‖E‖ := abs_filledC2HolderJet_values_le E 0 _
  have hE'n : ‖E'‖ ≤ 2 * ‖E‖ := by
    have h1 := norm_sub_le E (filledCylinderConstantC2Jet (filledDoublingA d) α K)
    have h2 := norm_filledCylinderConstantC2Jet_le (filledDoublingA d) α K
    linarith
  set h := S / 8 / k with hh
  have hh0 : 0 ≤ h := by positivity
  have hhS : h ≤ S / 4 := by
    rw [hh, div_le_iff₀ hk]
    nlinarith
  have hh1 : h ≤ 1 := by linarith
  have hSE : 0 ≤ S * ‖E‖ := mul_nonneg hS hn
  have hv (i : Fin 6) (p : FilledCylinder (filledDoublingA d)) : h * |values (E'.val i) p| ≤ S * ‖E‖ := by
    have h1 := mul_le_mul hhS ((abs_filledC2HolderJet_values_le E' i p).trans hE'n) (abs_nonneg _) (by positivity)
    linarith
  have hsq (x : ℝ) (hx : 0 ≤ x) : h ^ 2 * x ≤ h * x := by
    rw [sq, mul_assoc]
    exact mul_le_of_le_one_left (mul_nonneg hh0 hx) hh1
  have h1 := filledScaledPatchC2Norm_le E' (filledDoublingPhysicalEndCylinderMap d k (t.val, θ1) '' Z) hh0
    (A := 4 * (S * ‖E‖)) (J := S * ‖E‖) (by positivity) hSE
    (fun p hp => by
      obtain ⟨w, hw, rfl⟩ := hp
      have hw' : ‖w.val‖ ≤ S := hw
      have h2 := abs_filledC2HolderJet_sub_le E (filledDoublingPhysicalEndCylinderMap d k (t.val, θ1) w).1 t
        (θ1 + w.val.im / k) θ1
      have hb (x : ℝ) (hx : |x| ≤ ‖w.val‖) : |x / k| ≤ 2 * S := by
        rw [abs_div, abs_of_pos hk, div_le_iff₀ hk]
        nlinarith
      have h3 : |(filledDoublingPhysicalEndCylinderMap d k (t.val, θ1) w).1.val - t.val| ≤ 2 * S := by
        change |t.val + w.val.re / k - t.val| ≤ _
        rw [add_sub_cancel_left]
        exact hb _ (Complex.abs_re_le_norm _)
      have h4 : |θ1 + w.val.im / k - θ1| ≤ 2 * S := by
        rw [add_sub_cancel_left]
        exact hb _ (Complex.abs_im_le_norm _)
      have h5 := mul_le_mul_of_nonneg_left h3 hn
      have h6 := mul_le_mul_of_nonneg_left h4 hn
      change |values (E.val 0) (filledDoublingPhysicalEndCylinderMap d k (t.val, θ1) w) - K| ≤ _
      refine (show _ ≤ _ from h2).trans ?_
      linarith)
    (fun i p _ => by have := hv ⟨i.val + 1, by omega⟩ p; linarith)
    (fun i p _ => by have := (hsq _ (abs_nonneg _)).trans (hv ⟨i.val + 3, by omega⟩ p); linarith)
    (fun i => by
      have hq : ‖quotient (E'.val i)‖ ≤ ‖E'‖ := by
        have h : ‖quotient (E'.val i)‖ ≤ ‖E'.val i‖ := by rw [norm_source_eq]; exact le_max_right _ _
        exact h.trans (norm_filledC2HolderJet_coordinate_le E' i)
      have h2 : h ^ 2 * h ^ (α : ℝ) * ‖quotient (E'.val i)‖ ≤ h ^ 2 * ‖quotient (E'.val i)‖ := by
        rw [mul_right_comm]
        exact mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hh0 hh1 α.property)
      have h3 := (hsq _ (norm_nonneg (quotient (E'.val i)))).trans (mul_le_mul hhS (hq.trans hE'n) (norm_nonneg _) (by positivity))
      linarith)
  have h2 := filledPhysicalScaledPatchC2Norm_le d hk (by positivity : 0 ≤ S / 8) (t.val, θ1) Z E'
  have h3 := filledPhysicalScaledPatchC2Norm_eight_le d hk (by positivity : 0 ≤ S / 8) (t.val, θ1) hα1 Z E'
  rw [show 8 * (S / 8) = S by ring] at h3
  linarith

/-- The constant in the traces of a field of the filled sheet. -/
def fullCutJetConstant : ℝ := (256 * (1 + 2 * Real.exp 2) + 1) * (320 * 84480)

theorem fullCutJetConstant_pos : 0 < fullCutJetConstant := by unfold fullCutJetConstant; positivity

/-- Traces of a field of the filled sheet at a full cut: if the scaled norm of the field minus the constant `K` on the disk of
radius `S` is at most `M`, the traces are `K` and zero up to a multiple of `M`. -/
theorem correction_full_cut_traces_of_patch {d δ : ℝ} {α : ℝ≥0} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (hα1 : (α : ℝ) ≤ 1)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α) (t : Ici (filledDoublingA d)) (θ1 : ℝ)
    {S : ℝ} (hS : 0 < S) (hS1 : S ≤ 1) (hgap : S / filledDoublingScale d t.val < t.val - filledDoublingA d) {K M : ℝ}
    (hM : filledPhysicalScaledPatchC2Norm d (filledDoublingScale_pos hd0 hd t.property) (t.val, θ1) S
      {w : filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val, θ1) | ‖w.val‖ ≤ S}
      (filledNativeCorrectionC2Jet hd0 hd hα1 hδ hδ1 C U - filledCylinderConstantC2Jet (filledDoublingA d) α K) ≤ M) :
    FullCutTraces α d t.val θ1 S (filledNativeOmegaCorrection hd hα1 hδ hδ1 C U) (fun _ => K) (fun _ => 0)
      ((256 * (1 + 2 * Real.exp 2) + 1) * (320 * M)) := by
  have hk := filledDoublingScale_pos hd0 hd t.property
  have hint := fun θ => filled_receiving_circle_strict_interior_of_centre_gap d hk hS.le hgap θ1 θ
  set J := filledNativeCorrectionC2Jet hd0 hd hα1 hδ hδ1 C U with hJ
  let Z := {w : filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val, θ1) | ‖w.val‖ ≤ S}
  have hcircle : ∀ θ, holePolarPoint S 1 θ ∈ filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val, θ1) :=
    fun θ => (hint θ).le
  have hCZ : ∀ θ, (⟨holePolarPoint S 1 θ, hcircle θ⟩ :
      filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val, θ1)) ∈ Z := by
    intro θ
    change ‖holePolarPoint S 1 θ‖ ≤ S
    rw [holePolarPoint_norm hS.le zero_le_one θ, mul_one]
  have h1 := filledPhysicalCircleTrace_sub_constant_norm_le hk hS.le (t.val, θ1) hα1 Z Z hcircle hCZ hCZ J K hint
  have h2 := h1.trans (mul_le_mul_of_nonneg_left hM (by norm_num))
  have h3 := receivingNativeCircleConormalJet_norm_le hd0 hd hα1 hδ hδ1 t θ1 C U hS.le hS1 Z hcircle hCZ hint
  refine ⟨filledPhysicalCircleValueJet hk hS.le (t.val, θ1) hα1 Z hcircle hCZ J hint - circleC2ConstantJet α K,
    -receivingNativeCircleConormalJet hd0 hd hα1 hδ hδ1 t θ1 C U hS.le hS1 Z hcircle hCZ hint, ?_, fun θ => ⟨?_, ?_⟩⟩
  · rw [norm_neg]
    set v := ‖filledPhysicalCircleValueJet hk hS.le (t.val, θ1) hα1 Z hcircle hCZ J hint - circleC2ConstantJet α K‖
    set w := ‖filledPhysicalCircleNormalJet hk hS.le (t.val, θ1) hα1 Z hcircle hCZ J hint‖
    have hv : 0 ≤ v := norm_nonneg _
    have hw : 0 ≤ w := norm_nonneg _
    have hA : 0 ≤ 256 * (1 + 2 * Real.exp 2) := by positivity
    have h4 : (256 * (1 + 2 * Real.exp 2) * S + 1) * w ≤ (256 * (1 + 2 * Real.exp 2) + 1) * w :=
      mul_le_mul_of_nonneg_right (by nlinarith) hw
    have h5 : v ≤ (256 * (1 + 2 * Real.exp 2) + 1) * v := le_mul_of_one_le_left hv (by linarith)
    have h6 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 256 * (1 + 2 * Real.exp 2) + 1)
    calc _ ≤ v + (256 * (1 + 2 * Real.exp 2) * S + 1) * w := add_le_add le_rfl h3
      _ ≤ (256 * (1 + 2 * Real.exp 2) + 1) * (v + w) := by rw [mul_add]; linarith
      _ ≤ _ := h6
  · have h4 := filledNativeCircleValueJet_value hd0 hd hα1 hδ hδ1 t θ1 C U hS.le Z hcircle hCZ hint θ
    have h5 := filledNativeQuotientCorrection_real hd0 hd hα1 hδ hδ1 C U
      ⟨(filledPhysicalRadialCurve (filledDoublingScale d t.val) (t.val, θ1) θ S).1, (hint θ).le⟩
      (filledPhysicalRadialCurve (filledDoublingScale d t.val) (t.val, θ1) θ S).2
    refine (h5.symm.trans h4.symm).trans ?_
    change _ = K + (_ - K)
    ring
  · have h4 := receivingNativeCircleConormalJet_factor hd0 hd hα1 hδ hδ1 t θ1 C U hS.le hS1 Z hcircle hCZ hint θ
    have h5 := filledNativeCircleNormalJet_value hd0 hd hα1 hδ hδ1 t θ1 C U hS.le Z hcircle hCZ hint θ
    have h6 := (differentiableAt_filledNativeCorrectionRadialTrace hd0 hd hα1 hδ hδ1 t θ1 C U θ (hint θ)).derivWithin
      (uniqueDiffWithinAt_Ici S)
    change _ = 0 + -(values (receivingNativeCircleConormalJet hd0 hd hα1 hδ hδ1 t θ1 C U hS.le hS1 Z hcircle hCZ hint).val.1 θ)
    rw [h4]
    refine Eq.trans ?_ (congrArg (fun x => 0 + -(_ * x)) h5.symm)
    unfold filledPhysicalCutScaledConormalTrace
    refine (congrArg (_ * ·) h6).trans ?_
    ring

/-- **Traces of a field of the filled sheet at a full cut**: its value at the centre and zero, with error `O(S ‖J‖)`. -/
theorem correction_full_cut_traces {d δ : ℝ} {α : ℝ≥0} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (hα1 : (α : ℝ) ≤ 1)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α) (t : Ici (filledDoublingA d)) (θ1 : ℝ)
    {S : ℝ} (hS : 0 < S) (hS1 : S ≤ 1) (hgap : S / filledDoublingScale d t.val < t.val - filledDoublingA d) :
    FullCutTraces α d t.val θ1 S (filledNativeOmegaCorrection hd hα1 hδ hδ1 C U)
      (fun _ => filledNativeOmegaCorrection hd hα1 hδ hδ1 C U (t.val, θ1)) (fun _ => 0)
      (fullCutJetConstant * (S * ‖filledNativeCorrectionC2Jet hd0 hd hα1 hδ hδ1 C U‖)) := by
  have hKv : values ((filledNativeCorrectionC2Jet hd0 hd hα1 hδ hδ1 C U).val 0) (t, (θ1 : AddCircle (2 * Real.pi))) =
      filledNativeOmegaCorrection hd hα1 hδ hδ1 C U (t.val, θ1) := by
    have h := filledNativeCorrectionC2Jet_value hd0 hd hα1 hδ hδ1 C U (t.val, θ1) t.property
    have ht : halfLineRetraction (filledDoublingA d) t.val = t := Subtype.ext (halfLineRetraction_eq t.property)
    simp only [ht] at h
    exact h
  have h := correction_full_cut_traces_of_patch hd0 hd hα1 hδ hδ1 C U t θ1 hS hS1 hgap
    (filledPhysicalScaledPatch_sub_centre_le d (filledDoublingScale_pos hd0 hd t.property)
      (filledDoublingScale_ge_half hd0 hd t.property) hS.le hS1 t θ1 hα1 (filledNativeCorrectionC2Jet hd0 hd hα1 hδ hδ1 C U))
  rw [hKv] at h
  refine h.mono (le_of_eq ?_)
  unfold fullCutJetConstant
  ring

/-- A `C^{2,α}` jet on the circle is a `C^{1,α}` jet. -/
def circleC2ToC1Jet {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (f : CircleC2Jet α) : CircleC1Jet α :=
  ⟨(circleC2ValueHolderSource hα1 f, circleC2FirstHolderSource hα1 f),
    (mem_circleC1JetSubmodule_iff_derivative _).mpr (circleC2Jet_first_hasDerivAt f)⟩


theorem norm_circleC2ToC1Jet_le {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (f : CircleC2Jet α) :
    ‖circleC2ToC1Jet hα1 f‖ ≤ firstHolderProjectionConstant α * ‖f‖ :=
  max_le (norm_circleC2ValueHolderSource_le hα1 f) (norm_circleC2FirstHolderSource_le hα1 f)

theorem norm_circleC2ConstantJet_le (α : ℝ≥0) (K : ℝ) : ‖circleC2ConstantJet α K‖ ≤ |K| := by
  rw [norm_circleC2Jet_eq]
  refine max_le ((ContinuousMap.norm_le _ (abs_nonneg K)).mpr fun θ => le_of_eq rfl) (max_le ?_ ?_)
  · exact (ContinuousMap.norm_le _ (abs_nonneg K)).mpr fun θ => by
      change ‖(0 : ℝ)‖ ≤ |K|
      rw [norm_zero]; exact abs_nonneg K
  · change ‖(0 : Source (AddCircle (2 * Real.pi)) α)‖ ≤ |K|
    rw [norm_zero]; exact abs_nonneg K


end Steklov.Realization.Analytic
