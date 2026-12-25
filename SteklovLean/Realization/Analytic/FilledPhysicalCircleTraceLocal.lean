module

public import SteklovLean.Realization.Analytic.FilledNativeCircleValueIdentity

@[expose] public section

/-! The value and conormal traces on a cut circle do not depend on the patch used to construct them, and a constant can be
split off. So the traces minus a constant are controlled by the patch norm on any patch containing the circle, in particular
on a patch of the size of the cut. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_1f2aaea2_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The constant as a circle jet. -/
def circleC2ConstantJet (α : ℝ≥0) (K : ℝ) : CircleC2Jet α :=
  circleC2JetOfFunctions (ContinuousMap.const _ K) (ContinuousMap.const _ 0) 0
    (fun x => hasDerivAt_const x K) (fun x => hasDerivAt_const x (0 : ℝ))

theorem circleC2ConstantJet_value (α : ℝ≥0) (K : ℝ) (θ : AddCircle (2 * Real.pi)) :
    (circleC2ConstantJet α K).val.1 θ = K := rfl

section
variable {d k R : ℝ} (hk : 0 < k) (hR : 0 ≤ R) (base : ℝ × ℝ) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
  (Z Z' : Set (filledDoublingComplexEndDomain d k base))
  (hcircle : ∀ θ, holePolarPoint R 1 θ ∈ filledDoublingComplexEndDomain d k base)
  (hZ : ∀ θ, (⟨holePolarPoint R 1 θ, hcircle θ⟩ : filledDoublingComplexEndDomain d k base) ∈ Z)
  (hZ' : ∀ θ, (⟨holePolarPoint R 1 θ, hcircle θ⟩ : filledDoublingComplexEndDomain d k base) ∈ Z')
  (E : FilledC2HolderJet (filledDoublingA d) α) (K : ℝ)
  (hinterior : ∀ θ : AddCircle (2 * Real.pi), filledDoublingA d <
    (filledDoublingCentreCover k base (Complex.equivRealProdCLM (holePolarPoint R 1 θ))).1)

theorem filledPhysicalCircleValueJet_sub_constant :
    filledPhysicalCircleValueJet hk hR base hα1 Z hcircle hZ E hinterior - circleC2ConstantJet α K =
      filledPhysicalCircleValueJet hk hR base hα1 Z' hcircle hZ'
        (E - filledCylinderConstantC2Jet (filledDoublingA d) α K) hinterior := by
  apply circleC2Jet_ext_value
  intro θ
  change values (filledPhysicalCircleCoordinateTrace hk hR base Z hcircle hZ 0 (E.val 0)) θ - K =
    values (filledPhysicalCircleCoordinateTrace hk hR base Z' hcircle hZ' 0
      ((E - filledCylinderConstantC2Jet (filledDoublingA d) α K).val 0)) θ
  unfold filledPhysicalCircleCoordinateTrace
  rw [holePhysicalCircleTraceCLM_values, holePhysicalCircleTraceCLM_values, sourceRestriction_values,
    sourceRestriction_values, filledPhysicalCoordinateSource_values, filledPhysicalCoordinateSource_values, pow_zero,
    inv_one, one_mul, one_mul]
  rfl

theorem filledPhysicalCircleNormalJet_sub_constant :
    filledPhysicalCircleNormalJet hk hR base hα1 Z hcircle hZ E hinterior =
      filledPhysicalCircleNormalJet hk hR base hα1 Z' hcircle hZ'
        (E - filledCylinderConstantC2Jet (filledDoublingA d) α K) hinterior := by
  have key (i : Fin 6) (hi : ∀ p, values ((filledCylinderConstantC2Jet (filledDoublingA d) α K).val i) p = 0)
      (θ : AddCircle (2 * Real.pi)) :
      values (filledPhysicalCircleCoordinateTrace hk hR base Z hcircle hZ 1 (E.val i)) θ =
        values (filledPhysicalCircleCoordinateTrace hk hR base Z' hcircle hZ' 1
          ((E - filledCylinderConstantC2Jet (filledDoublingA d) α K).val i)) θ := by
    unfold filledPhysicalCircleCoordinateTrace
    rw [holePhysicalCircleTraceCLM_values, holePhysicalCircleTraceCLM_values, sourceRestriction_values,
      sourceRestriction_values, filledPhysicalCoordinateSource_values, filledPhysicalCoordinateSource_values]
    congr 1
    change _ = values (E.val i) _ - values ((filledCylinderConstantC2Jet (filledDoublingA d) α K).val i) _
    rw [hi, sub_zero]
    rfl
  apply circleC1Jet_ext_value
  intro θ
  change values (filledPhysicalCircleNormalTrace hk hR base hα1 Z hcircle hZ E) θ =
    values (filledPhysicalCircleNormalTrace hk hR base hα1 Z' hcircle hZ' _) θ
  rw [filledPhysicalCircleNormalTrace_values, filledPhysicalCircleNormalTrace_values, key 1 (fun _ => rfl) θ,
    key 2 (fun _ => rfl) θ]

include hZ' in
/-- The traces minus the constant are controlled on any patch containing the circle. -/
theorem filledPhysicalCircleTrace_sub_constant_norm_le :
    ‖filledPhysicalCircleValueJet hk hR base hα1 Z hcircle hZ E hinterior - circleC2ConstantJet α K‖ +
        ‖filledPhysicalCircleNormalJet hk hR base hα1 Z hcircle hZ E hinterior‖ ≤
      320 * filledPhysicalScaledPatchC2Norm d hk base R Z'
        (E - filledCylinderConstantC2Jet (filledDoublingA d) α K) := by
  rw [filledPhysicalCircleValueJet_sub_constant hk hR base hα1 Z Z' hcircle hZ hZ' E K hinterior,
    filledPhysicalCircleNormalJet_sub_constant hk hR base hα1 Z Z' hcircle hZ hZ' E K hinterior]
  exact filledPhysicalCircleTrace_pair_norm_le d hk hR base hα1 Z' hcircle hZ' _ hinterior

end


end Steklov.Realization.Analytic
