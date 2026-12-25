module

public import SteklovLean.Realization.Analytic.FilledPeriodizedSeedResidual

@[expose] public section

/-! Uniform geometric tail thresholds and the actual asymptotic constant
of the constructed homogeneous quotient candidate. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter

theorem filledDoublingArticleOmega_far_height {d t : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (ht : filledDoublingA d+12≤t) (θ : ℝ) : filledDoublingArticleOmega d (t,θ)=1 := by
  have hs : (1/2:ℝ)≤Real.sqrt (1-(filledDoublingC d)^2) := by
    have h := Real.sqrt_le_sqrt (show (1/2:ℝ)^2≤1-(filledDoublingC d)^2 by
      rw [filledDoublingC_sq hd]; linarith [hd0.lower])
    simpa only [Real.sqrt_sq (by norm_num : (0:ℝ)≤1/2)] using h
  have hw : (1/4:ℝ)≤filledDoublingWaist d := by
    unfold filledDoublingWaist
    nlinarith [mul_le_mul (filledDoublingC_lower hd) hs (by norm_num : (0:ℝ)≤1/2)
      (filledDoublingC_pos hd).le]
  have hm := mul_le_mul hw (show (12:ℝ)≤t-filledDoublingA d by linarith)
    (by norm_num : (0:ℝ)≤12) (filledDoublingWaist_pos hd0 hd).le
  have hH : 3≤filledDoublingHeight d t := by
    unfold filledDoublingHeight
    linarith [Real.sqrt_nonneg (1-(filledDoublingC d)^2)]
  apply filledDoublingArticleOmega_end hd0 hd
  have hn := filledDoublingNativeImmersion_norm_sq hd0 hd t θ
  unfold filledDoublingRadiusSq at hn
  nlinarith [sq_nonneg (filledDoublingScale d t),
    norm_nonneg ((filledDoublingNativeImmersion hd0 hd).toFun (t,θ))]

theorem filledPhysicalQuotientSeed_zero_far {d R : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (t0 : Ici (filledDoublingA d)) (θ0 : ℝ)
    (f : CircleC2Jet α) (p : FilledCylinder (filledDoublingA d)) (hp : t0.val+6≤p.1.val) :
    filledPhysicalQuotientSeed t0 θ0 R f p=0 := by
  have hk := (filledDoublingC_lower hd).trans (filledDoublingScale_lower hd0 hd t0.property)
  apply physicalCentreQuotientPeriodization_zero_radial (t0.val,θ0)
    (holeCartesianFixedCutoffComplexValue R f) (fun z hz ↦ holeCartesianFixedCutoffComplexValue_zero f z hz)
  have hprod : 3≤filledDoublingScale d t0.val*(p.1.val-t0.val) := by nlinarith
  exact hprod.trans (le_abs_self _)


end Steklov.Realization.Analytic
