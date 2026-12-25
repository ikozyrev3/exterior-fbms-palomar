module

public import SteklovLean.Realization.Analytic.NeckFirstBounds
public import SteklovLean.Realization.Analytic.NeckFirstDN

@[expose] public section

/-! # Genuine exponential growth bounds for the zero-gauge first-mode profiles -/
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Interface Set

theorem cosh_le_exp_abs (t : ℝ) : Real.cosh t ≤ Real.exp |t| := by
  have he : Real.exp (-|t|) ≤ Real.exp |t| := Real.exp_le_exp.mpr (by linarith [abs_nonneg t])
  rw [← Real.cosh_abs,Real.cosh_eq]
  linarith

theorem abs_sinh_le_exp_abs (t : ℝ) : |Real.sinh t| ≤ Real.exp |t| := by
  rw [Real.abs_sinh,Real.sinh_eq]
  linarith [Real.exp_pos |t|,Real.exp_pos (-|t|)]

theorem abs_firstGrowing_le_exp (t : ℝ) : |firstGrowing t| ≤ 2*Real.exp |t| := by
  have ht : |t| ≤ Real.exp |t| := by linarith [Real.add_one_le_exp |t|]
  have hf := mul_le_mul_of_nonneg_left (abs_firstField_le t) (abs_nonneg t)
  have ha := abs_add_le (Real.sinh t) (t*firstField t)
  rw [abs_mul] at ha
  unfold firstGrowing
  nlinarith [abs_sinh_le_exp_abs t]

theorem abs_firstGrowingDerivative_le_exp (t : ℝ) : |firstGrowingDerivative t| ≤ 3*Real.exp |t| := by
  have ht : |t| ≤ Real.exp |t| := by linarith [Real.add_one_le_exp |t|]
  have h1 : 1 ≤ Real.exp |t| := Real.one_le_exp_iff.mpr (abs_nonneg t)
  have hf := abs_firstField_le t
  have hd := mul_le_mul_of_nonneg_left (abs_firstDerivative_le t) (abs_nonneg t)
  have ha := abs_add_le (Real.cosh t+firstField t) (t*firstDerivative t)
  have hb := abs_add_le (Real.cosh t) (firstField t)
  rw [abs_mul] at ha
  rw [abs_of_pos (Real.cosh_pos t)] at hb
  unfold firstGrowingDerivative
  nlinarith [cosh_le_exp_abs t]

/-- A compact core and a genuine two-sided exponential tail give a global
exponential bound. The tail inequality remains an explicit hypothesis. -/
theorem exists_exp_abs_bound_of_tail (F : C(ℝ,ℝ)) (A : ℝ) (hA : 0 ≤ A)
    (htail : ∀ t : ℝ, 1 ≤ |t| → |F t| ≤ A*Real.exp |t|) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t, |F t| ≤ K*Real.exp |t| := by
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image (F.continuous.abs.continuousOn : ContinuousOn (fun t : ℝ => |F t|) (Icc (-1) 1))
  refine ⟨max A (max M 0),le_trans hA (le_max_left _ _),?_⟩
  intro t
  by_cases ht : 1 ≤ |t|
  · exact (htail t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have ht' : t ∈ Icc (-1) 1 := by
      have ha : |t| < 1 := lt_of_not_ge ht
      exact ⟨(abs_lt.mp ha).1.le,(abs_lt.mp ha).2.le⟩
    have hm : |F t| ≤ M := hM (mem_image_of_mem _ ht')
    have hK : 0 ≤ max A (max M 0) := le_trans (le_max_right M 0) (le_max_right _ _)
    exact hm.trans ((le_trans (le_max_left M 0) (le_max_right _ _)).trans
      (le_mul_of_one_le_right hK (Real.one_le_exp_iff.mpr (abs_nonneg t))))

/-- The actual even source profile and its actual derivative have a global
exponential growth constant depending only on the fixed cutoff. -/
theorem exists_firstCoreCauchy_exp_bound (χ : ForceProfileCutoff) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t,
      |firstCoreCauchy χ t| + |firstCauchyDerivative (fullCoreSource χ) t| ≤ K*Real.exp |t| := by
  let B := |firstCauchyB (fullCoreSource χ) 1 / 2|
  let A := 5/(4*Real.pi)+2*B
  have hA : 0 ≤ A := by dsimp [A,B]; positivity
  let F : C(ℝ,ℝ) := ⟨fun t => |firstCoreCauchy χ t|+|firstCauchyDerivative (fullCoreSource χ) t|,
    (firstCoreCauchy_c2 χ).continuous.abs.add
      ((continuous_iff_continuousAt.mpr fun t => (hasDerivAt_firstCauchyDerivative (continuous_fullCoreSource χ) t).continuousAt).abs)⟩
  have hpos (t : ℝ) (ht : 1 ≤ t) : F t ≤ A*Real.exp t := by
    have h0 := norm_sub_le ((1/(4*Real.pi))*firstGrowing t) ((firstCauchyB (fullCoreSource χ) 1/2)*firstField t)
    have h1 := norm_sub_le ((1/(4*Real.pi))*firstGrowingDerivative t) ((firstCauchyB (fullCoreSource χ) 1/2)*firstDerivative t)
    have he : firstCauchyDerivative (fullCoreSource χ) t =
        (1/(4*Real.pi))*firstGrowingDerivative t - (firstCauchyB (fullCoreSource χ) 1/2)*firstDerivative t := by
      rw [← (hasDerivAt_firstCauchy (continuous_fullCoreSource χ) t).deriv]
      exact firstCoreCauchy_derivative_tail χ ht
    simp only [Real.norm_eq_abs] at h0 h1
    rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 1/(4*Real.pi))] at h0 h1
    have hg := abs_firstGrowing_le_exp t
    have hgd := abs_firstGrowingDerivative_le_exp t
    rw [abs_of_nonneg (by linarith : 0 ≤ t)] at hg hgd
    have hb0 := mul_le_mul_of_nonneg_left (abs_firstField_le t) (abs_nonneg (firstCauchyB (fullCoreSource χ) 1/2))
    have hb1 := mul_le_mul_of_nonneg_left (abs_firstDerivative_le t) (abs_nonneg (firstCauchyB (fullCoreSource χ) 1/2))
    have hg0 := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 1/(4*Real.pi))
    have hg1 := mul_le_mul_of_nonneg_left hgd (by positivity : 0 ≤ 1/(4*Real.pi))
    have hbe := mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr (by linarith : 0 ≤ t)) (show 0 ≤ B by dsimp [B]; positivity)
    change |firstCoreCauchy χ t|+|firstCauchyDerivative (fullCoreSource χ) t| ≤ _
    rw [firstCoreCauchy_tail χ ht,he]
    dsimp only [A,B] at *
    calc
      _ ≤ (1/(4*Real.pi))*(2*Real.exp t) + B*Real.exp t +
          (1/(4*Real.pi))*(3*Real.exp t) + B*Real.exp t := by
        dsimp only [B]
        linarith only [h0,h1,hg0,hg1,hb0,hb1,hbe]
      _ = _ := by dsimp only [A,B]; ring
  obtain ⟨K,hK,hbound⟩ := exists_exp_abs_bound_of_tail F A hA (by
    intro t ht
    rw [abs_of_nonneg (show 0 ≤ F t by dsimp [F]; positivity)]
    by_cases ht0 : 0 ≤ t
    · simpa only [abs_of_nonneg ht0] using hpos t (by simpa only [abs_of_nonneg ht0] using ht)
    · have ht1 : 1 ≤ -t := by simpa only [abs_of_neg (lt_of_not_ge ht0)] using ht
      have he : F t = F (-t) := by
        dsimp only [F,ContinuousMap.coe_mk]
        rw [firstCoreCauchy_even χ t,firstCauchyDerivative_odd (fullCoreSource_even χ) t,abs_neg]
      rw [he,abs_of_neg (lt_of_not_ge ht0)]
      exact hpos (-t) ht1)
  refine ⟨K,hK,fun t => ?_⟩
  change F t ≤ _
  exact (le_abs_self _).trans (hbound t)

end Steklov.Realization.Analytic.Neck
