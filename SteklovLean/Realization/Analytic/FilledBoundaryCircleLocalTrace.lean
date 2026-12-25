module

public import SteklovLean.Realization.Analytic.FilledBoundaryCircleJets
public import SteklovLean.Realization.Analytic.FilledPhysicalCircleTraceLocal
public import SteklovLean.Realization.Analytic.FilledPhysicalPatchRadius
public import SteklovLean.Realization.Analytic.FilledReflectedLocalInterpolation

@[expose] public section

/-! Traces of a Neumann jet on the cut of radius `R` around a boundary centre. If the jet is within `A` of the constant
`K` at distance at most `3R` from the centre, and its norm is at most `J` after scaling, then its value trace minus `K`
and its radial trace are at most a fixed multiple of `A + J`. Only the values near the cut enter, not those in a fixed
patch around the centre. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_449ae0e3_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem filledJetRobinValue_sub_constant {a : ℝ} {α : ℝ≥0} (U : FilledC2HolderJet a α)
    (hB : ∀ θ, filledJetRobinValue 0 U θ = 0) (K : ℝ) (θ : AddCircle (2 * Real.pi)) :
    filledJetRobinValue 0 (U - filledCylinderConstantC2Jet a α K) θ = 0 := by
  have h := hB θ
  unfold filledJetRobinValue at h ⊢
  rw [zero_mul, sub_zero] at h ⊢
  exact (sub_zero _).trans h

theorem filledShiftedNeumannJet_sub_constant {a : ℝ} {α : ℝ≥0} (hα : 0 < (α : ℝ)) (U : FilledC2HolderJet a α)
    (hB : ∀ θ, filledJetRobinValue 0 U θ = 0) (ℓ K : ℝ) :
    filledShiftedNeumannJet hα U hB ℓ - filledCylinderConstantC2Jet a α K =
      filledShiftedNeumannJet hα (U - filledCylinderConstantC2Jet a α K) (filledJetRobinValue_sub_constant U hB K) ℓ := by
  apply filledC2HolderJet_ext_value
  intro p
  rfl

section
variable {d k R : ℝ} {α : ℝ≥0} (hk : 0 < k) (hklo : 1 / 2 ≤ k) (hR : 0 < R) (hR1 : R ≤ 1) (θ0 : ℝ)
  (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (U : FilledC2HolderJet (filledDoublingA d) α)
  (hB : ∀ θ, filledJetRobinValue 0 U θ = 0)

theorem filledBoundaryCircleJets_sub_constant_norm_le {A J K : ℝ} (hA : 0 ≤ A) (hJ : 0 ≤ J)
    (hv : ∀ s : Ici (filledDoublingA d), s.val ≤ filledDoublingA d + 3 * R → ∀ y : ℝ, |y - θ0| ≤ 3 * R →
      |values (U.val 0) (s, (y : AddCircle (2 * Real.pi))) - K| ≤ A)
    (hjet : ∀ h : ℝ, 0 < h → h ≤ R / 4 →
      ‖U - filledCylinderConstantC2Jet (filledDoublingA d) α K‖ * h ^ 2 * (2 * h) ^ (α : ℝ) ≤ J) :
    ‖filledBoundaryCircleValueJet hk hklo hR.le hR1 θ0 hα hα1 U hB - circleC2ConstantJet α K‖ +
        ‖filledBoundaryCircleNormalJet hk hklo hR.le hR1 θ0 hα hα1 U hB‖ ≤
      320 * (512 * (25 * A + 130 * J)) := by
  let base : ℝ × ℝ := (filledDoublingA d + 3, θ0)
  let Z' : Set (filledDoublingComplexEndDomain d k base) := {z | ‖z.val‖ ≤ R}
  have hZ' : ∀ θ, (⟨holePolarPoint R 1 θ, filledBoundaryCircle_mem_domain d hk hklo hR.le hR1 θ0 θ⟩ :
      filledDoublingComplexEndDomain d k base) ∈ Z' := by
    intro θ
    change ‖holePolarPoint R 1 θ‖ ≤ R
    rw [holePolarPoint_norm hR.le (by norm_num : (0 : ℝ) ≤ 1), mul_one]
  have h1 := filledPhysicalCircleTrace_sub_constant_norm_le hk hR.le base hα1 (filledBoundaryCirclePatch d k θ0) Z'
    (filledBoundaryCircle_mem_domain d hk hklo hR.le hR1 θ0) (filledBoundaryCircle_mem_patch d hk hklo hR.le hR1 θ0) hZ'
    (filledShiftedNeumannJet hα U hB 3) K (filled_shift_three_cut_circle_strict_interior d hk hklo hR.le hR1 θ0)
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [filledShiftedNeumannJet_sub_constant]
  set h := R / (8 * k) with hhdef
  have hh : 0 < h := div_pos hR (by positivity)
  have hstep : h ≤ R / 4 := by
    apply (div_le_iff₀ (by positivity : 0 < 8 * k)).mpr
    nlinarith [mul_nonneg hR.le (show 0 ≤ 2 * k - 1 by linarith)]
  have hlocal := filledShiftedNeumannJet_local_interpolation (ℓ := 3) hα
    (U - filledCylinderConstantC2Jet (filledDoublingA d) α K) (filledJetRobinValue_sub_constant U hB K)
    (filledDoublingPhysicalEndCylinderMap d k base '' Z') hh hA hJ (by
      rintro p ⟨z, hz, rfl⟩
      have hz' : ‖z.val‖ ≤ R := hz
      have hre : |z.val.re / k| ≤ 2 * R := by
        rw [abs_div, abs_of_pos hk, div_le_iff₀ hk]
        nlinarith [(Complex.abs_re_le_norm z.val).trans hz', mul_nonneg hR.le (show 0 ≤ 2 * k - 1 by linarith)]
      have him : |z.val.im / k| ≤ 2 * R := by
        rw [abs_div, abs_of_pos hk, div_le_iff₀ hk]
        nlinarith [(Complex.abs_im_le_norm z.val).trans hz', mul_nonneg hR.le (show 0 ≤ 2 * k - 1 by linarith)]
      refine ⟨θ0 + z.val.im / k, rfl, fun s _ hs2 y hy => ?_⟩
      have hs3 : s.val ≤ filledDoublingA d + |filledDoublingA d + 3 + z.val.re / k - 3 - filledDoublingA d| + 2 * h :=
        hs2
      rw [show filledDoublingA d + 3 + z.val.re / k - 3 - filledDoublingA d = z.val.re / k by ring] at hs3
      refine hv s (by linarith) y ?_
      rw [abs_le] at him ⊢
      constructor <;> linarith [hy.1, hy.2])
    (hjet h hh hstep)
  have ht := filledPhysicalScaledPatchC2Norm_le d hk (by positivity : 0 ≤ R / 8) base Z'
    (filledShiftedNeumannJet hα (U - filledCylinderConstantC2Jet (filledDoublingA d) α K)
      (filledJetRobinValue_sub_constant U hB K) 3)
  rw [show (R / 8) / k = h by rw [hhdef]; field_simp] at ht
  have hs := filledPhysicalScaledPatchC2Norm_eight_le d hk (by positivity : 0 ≤ R / 8) base hα1 Z'
    (filledShiftedNeumannJet hα (U - filledCylinderConstantC2Jet (filledDoublingA d) α K)
      (filledJetRobinValue_sub_constant U hB K) 3)
  rw [show 8 * (R / 8) = R by ring] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (ht.trans hlocal) (by norm_num))

end


end Steklov.Realization.Analytic
