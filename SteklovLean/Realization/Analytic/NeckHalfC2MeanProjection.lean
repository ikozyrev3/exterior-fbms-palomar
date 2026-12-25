module

public import SteklovLean.Realization.Analytic.Holder.IntervalJetValueExt
public import SteklovLean.Realization.Analytic.NeckHalfMeanZeroC2

@[expose] public section

/-! Explicit constant mode and bounded mean removal on the genuine complete
half Neumann C2 space. No mean-zero condition is silently imposed on traces. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic.Neck
open Holder Set

def halfConstantC2Jet (α : ℝ≥0) (c : ℝ) : HalfNeumannC2Jet α :=
  ⟨⟨(BoundedContinuousFunction.const NeckHalfAngle c,
      (0,0)),by
    intro x y
    constructor
    · change c-c=intervalIntegralCLM _ x.val y.val 0
      simp
    · change (0 : ℝ)-0=intervalIntegralCLM _ x.val y.val 0
      simp⟩,
    (mem_halfNeumannC2Submodule_iff α _).mpr (fun _ ↦ rfl)⟩

theorem halfConstantC2Jet_mean (α : ℝ≥0) (c : ℝ) :
    halfNeumannC2MeanCLM α (halfConstantC2Jet α c)=c := by
  change Real.pi⁻¹*(∫ s in (-(Real.pi/2))..(Real.pi/2), c)=c
  simp only [intervalIntegral.integral_const,smul_eq_mul]
  field_simp [Real.pi_ne_zero]
  <;> ring

theorem norm_halfConstantC2Jet_le (α : ℝ≥0) (c : ℝ) : ‖halfConstantC2Jet α c‖≤‖c‖ := by
  change max ‖BoundedContinuousFunction.const NeckHalfAngle c‖ (max ‖(0 : NeckHalfAngle →ᵇ ℝ)‖ ‖(0 : Source NeckHalfAngle α)‖)≤‖c‖
  simp only [norm_zero,max_self]
  exact max_le (BoundedContinuousFunction.norm_const_le _) (norm_nonneg c)

def halfConstantC2LinearMap (α : ℝ≥0) : ℝ →ₗ[ℝ] HalfNeumannC2Jet α where
  toFun := halfConstantC2Jet α
  map_add' c d := by apply Subtype.ext; apply intervalJet_ext_value (by linarith [Real.pi_pos]); intro x; rfl
  map_smul' c d := by apply Subtype.ext; apply intervalJet_ext_value (by linarith [Real.pi_pos]); intro x; rfl

def halfConstantC2CLM (α : ℝ≥0) : ℝ →L[ℝ] HalfNeumannC2Jet α :=
  (halfConstantC2LinearMap α).mkContinuous 1 (fun c ↦ by
    change ‖halfConstantC2Jet α c‖≤1*‖c‖
    simpa only [one_mul] using! norm_halfConstantC2Jet_le α c)

theorem norm_halfConstantC2CLM_le (α : ℝ≥0) : ‖halfConstantC2CLM α‖≤1 := by
  unfold halfConstantC2CLM
  exact LinearMap.mkContinuous_norm_le _ (by norm_num) _

theorem norm_halfNeumannC2MeanCLM_le (α : ℝ≥0) : ‖halfNeumannC2MeanCLM α‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  have hi := norm_intervalIntegralLinear_le
    (show -(Real.pi/2)≤Real.pi/2 by linarith [Real.pi_pos]) (-(Real.pi/2)) (Real.pi/2) f.val.val.1
  have hπ : |Real.pi/2-(-(Real.pi/2))|=Real.pi := by
    rw [show Real.pi/2-(-(Real.pi/2))=Real.pi by ring,abs_of_pos Real.pi_pos]
  rw [hπ] at hi
  have he (n : ℝ) : Real.pi⁻¹*(Real.pi*n)=n := by
    rw [← mul_assoc,inv_mul_cancel₀ Real.pi_ne_zero,one_mul]
  have hnorm (r : ℝ) : ‖Real.pi⁻¹*r‖=Real.pi⁻¹*‖r‖ := by
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr Real.pi_pos)]
  calc
    ‖halfNeumannC2MeanCLM α f‖ = Real.pi⁻¹*‖intervalIntegralLinear
        (show -(Real.pi/2)≤Real.pi/2 by linarith [Real.pi_pos]) (-(Real.pi/2)) (Real.pi/2) f.val.val.1‖ := by
      change ‖Real.pi⁻¹*intervalIntegralLinear _ _ _ f.val.val.1‖=_
      exact hnorm _
    _ ≤ Real.pi⁻¹*(Real.pi*‖f.val.val.1‖) := mul_le_mul_of_nonneg_left hi (inv_pos.mpr Real.pi_pos).le
    _ = ‖f.val.val.1‖ := he _
    _ ≤ 1*‖f‖ := by simpa only [one_mul] using! norm_fst_le f.val.val

def halfC2RemoveMeanCLM (α : ℝ≥0) : HalfNeumannC2Jet α →L[ℝ] HalfNeumannC2Jet α :=
  ContinuousLinearMap.id ℝ _-(halfConstantC2CLM α).comp (halfNeumannC2MeanCLM α)

theorem halfC2RemoveMeanCLM_mean (α : ℝ≥0) (f : HalfNeumannC2Jet α) :
    halfNeumannC2MeanCLM α (halfC2RemoveMeanCLM α f)=0 := by
  change halfNeumannC2MeanCLM α (f-halfConstantC2CLM α (halfNeumannC2MeanCLM α f))=0
  rw [map_sub]
  exact sub_eq_zero.mpr (halfConstantC2Jet_mean α (halfNeumannC2MeanCLM α f)).symm

def halfC2MeanZeroProjectionCLM (α : ℝ≥0) : HalfNeumannC2Jet α →L[ℝ] HalfMeanZeroC2Jet α :=
  (halfC2RemoveMeanCLM α).codRestrict (halfMeanZeroC2Submodule α) (halfC2RemoveMeanCLM_mean α)

theorem norm_halfC2MeanZeroProjectionCLM_le (α : ℝ≥0) :
    ‖halfC2MeanZeroProjectionCLM α‖≤2 := by
  have hM := norm_halfNeumannC2MeanCLM_le α
  have hC := norm_halfConstantC2CLM_le α
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  change ‖f-halfConstantC2CLM α (halfNeumannC2MeanCLM α f)‖≤_
  have h1 : ‖halfConstantC2CLM α (halfNeumannC2MeanCLM α f)‖≤‖f‖ :=
    ((halfConstantC2CLM α).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right hC (norm_nonneg _)).trans (by
        simpa only [one_mul] using ((halfNeumannC2MeanCLM α).le_opNorm f).trans
          (mul_le_mul_of_nonneg_right hM (norm_nonneg f))))
  exact (norm_sub_le _ _).trans ((add_le_add le_rfl h1).trans_eq (two_mul ‖f‖).symm)


end Steklov.Realization.Analytic.Neck
