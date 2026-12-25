module

public import SteklovLean.Realization.Analytic.NeckFirstAngularField
public import SteklovLean.Realization.Analytic.NeckFirstBanach
public import SteklovLean.Realization.Analytic.NeckFirstEndUniformBounds

@[expose] public section

/-! # Uniform actual third-derivative bounds for the zero-gauge first end solution -/
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Interface

def firstEndThirdValue (χ : ForceProfileCutoff) (S a b t : ℝ) : ℝ :=
  firstEndCoefficient χ S a b*deriv (fullCoreSource χ) t +
    (4*zeroField t*neckPotential t)*firstEndSolution χ S a b t +
      (1-2*neckPotential t)*firstEndSolutionDerivative χ S a b t

theorem hasDerivAt_firstEndSecondMap (χ : ForceProfileCutoff) (S a b t : ℝ) :
    HasDerivAt (firstEndSecondMap χ S a b) (firstEndThirdValue χ S a b t) t := by
  apply ((((contDiff_fullCoreSource χ).differentiable (by norm_num) t).hasDerivAt.const_mul
    (firstEndCoefficient χ S a b)).add
    ((((hasDerivAt_neckPotential t).const_mul 2).const_sub 1).mul
      (hasDerivAt_firstEndSolution χ S a b t))).congr_deriv
  unfold firstEndThirdValue
  ring

theorem firstEndCoefficient_uniform_bound (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold ≤ S) (a b : ℝ) :
    |firstEndCoefficient χ S a b| ≤ 16*Real.pi*(|a|+|b|) := by
  apply (firstEndCoefficient_bound χ hS a b).trans
  have he : Real.exp (-S) ≤ 1 := Real.exp_le_one_iff.mpr (by have h := firstDNThreshold_one_le.trans hS; linarith)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 16*Real.pi*(|a|+|b|))

def firstEndC3UniformConstant (χ : ForceProfileCutoff) : ℝ :=
  16*Real.pi*(coreValueBound χ+coreDerivativeBound χ)+8*firstEndC1UniformConstant χ

theorem firstEndC3UniformConstant_nonneg (χ : ForceProfileCutoff) : 0 ≤ firstEndC3UniformConstant χ := by
  unfold firstEndC3UniformConstant
  positivity [coreValueBound_nonneg χ,coreDerivativeBound_nonneg χ,firstEndC1UniformConstant_nonneg χ]

/-- Actual value, first and second radial derivatives and the genuine third
 derivative are uniformly bounded independently of the neck length. -/
theorem firstEndSolution_c3_uniform (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold ≤ S) (a b : ℝ) (t : Set.Icc (-S) S) :
    |firstEndSolution χ S a b t.val|+|firstEndSolutionDerivative χ S a b t.val|+
      |firstEndSecondMap χ S a b t.val|+|firstEndThirdValue χ S a b t.val| ≤
        firstEndC3UniformConstant χ*(|a|+|b|) := by
  have h01 := firstEndSolution_c1_uniform χ hS a b t
  have hU : |firstEndSolution χ S a b t.val| ≤ firstEndC1UniformConstant χ*(|a|+|b|) := by
    linarith [abs_nonneg (firstEndSolutionDerivative χ S a b t.val)]
  have hV : |firstEndSolutionDerivative χ S a b t.val| ≤ firstEndC1UniformConstant χ*(|a|+|b|) := by
    linarith [abs_nonneg (firstEndSolution χ S a b t.val)]
  have hc := firstEndCoefficient_uniform_bound χ hS a b
  have hQ : |firstEndCoefficient χ S a b| * |fullCoreSource χ t.val| ≤
      16*Real.pi*coreValueBound χ*(|a|+|b|) := by
    exact (mul_le_mul hc (coreValueBound_spec χ t.val) (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hD : |firstEndCoefficient χ S a b| * |deriv (fullCoreSource χ) t.val| ≤
      16*Real.pi*coreDerivativeBound χ*(|a|+|b|) := by
    exact (mul_le_mul hc (coreDerivativeBound_spec χ t.val) (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hp : |1-2*neckPotential t.val| ≤ 1 := by
    rw [abs_sub_comm]
    exact abs_firstJacobiCoefficient_le _
  have hpU := (mul_le_mul hp hU (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1))
  have hpV := (mul_le_mul hp hV (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1))
  have hpot : |4*zeroField t.val*neckPotential t.val| ≤ 4 := by
    have hm := mul_le_mul (abs_zeroField_le t.val) (abs_neckPotential_le t.val) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    simp only [abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    nlinarith only [hm]
  have hpotU := mul_le_mul hpot hU (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
  have h2 : |firstEndSecondMap χ S a b t.val| ≤
      (16*Real.pi*coreValueBound χ+firstEndC1UniformConstant χ)*(|a|+|b|) := by
    have ha := abs_add_le (firstEndCoefficient χ S a b*fullCoreSource χ t.val)
      ((1-2*neckPotential t.val)*firstEndSolution χ S a b t.val)
    simp only [abs_mul] at ha
    change |firstEndCoefficient χ S a b*fullCoreSource χ t.val+
      (1-2*neckPotential t.val)*firstEndSolution χ S a b t.val| ≤ _
    nlinarith only [ha,hQ,hpU]
  have h3 : |firstEndThirdValue χ S a b t.val| ≤
      (16*Real.pi*coreDerivativeBound χ+5*firstEndC1UniformConstant χ)*(|a|+|b|) := by
    have ha := abs_add_le (firstEndCoefficient χ S a b*deriv (fullCoreSource χ) t.val+
      (4*zeroField t.val*neckPotential t.val)*firstEndSolution χ S a b t.val)
      ((1-2*neckPotential t.val)*firstEndSolutionDerivative χ S a b t.val)
    have hb := abs_add_le (firstEndCoefficient χ S a b*deriv (fullCoreSource χ) t.val)
      ((4*zeroField t.val*neckPotential t.val)*firstEndSolution χ S a b t.val)
    simp only [abs_mul] at ha hb hpotU
    unfold firstEndThirdValue
    nlinarith only [ha,hb,hD,hpotU,hpV]
  unfold firstEndC3UniformConstant
  nlinarith [mul_nonneg (firstEndC1UniformConstant_nonneg χ) (show 0 ≤ |a|+|b| by positivity)]

end Steklov.Realization.Analytic.Neck
