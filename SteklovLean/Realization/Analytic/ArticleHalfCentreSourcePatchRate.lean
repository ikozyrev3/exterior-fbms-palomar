module

public import Mathlib.Topology.Order.Filter
public import SteklovLean.Realization.Analytic.FilledCorrectionArticleCutRadius
public import SteklovLean.Realization.Analytic.HoleNativePatchSmallness
public import SteklovLean.Realization.Analytic.HoleSourceTraceLogRatePolynomial

@[expose] public section

/-! Polynomial article-scale control of the actual native source patch in the
all-error half-lift witness. This is a local height contribution; it does not
identify a norm on the whole punctured sheet. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Filter
open scoped Topology
open Steklov.Realization.Analytic.Interface

def holeNativeSourcePatchArticleRateConstant (α : ℝ≥0) (δ L C : ℝ) : ℝ :=
  filledNativePatchNormFactor *
    (25*holeResidualCorrectionRatePolynomialConstant α L+
      65*filledCorrectionPolynomialConstant α δ L*
        holeResidualSharpCompactConstant α) * C^41 *
      (2*(1+|Real.log (5/2)|))^2

/-- Under the exact logarithmic neck coupling, the correction term in the
physical source-patch estimate has the article's `R |log τ|^43` size. The
radius is the article cut radius, and all source-height parameters remain
explicit. -/
theorem holeNativeCorrectionPatchBound_le_article_log_power
    {α : ℝ≥0} (hα : 0<(α : ℝ)) {δ L d t R τ C N : ℝ}
    (hδ : 0<δ) (hδ1 : δ<1) (hd0 : FilledPole d) (hd : d≤1/2)
    (ht0 : filledDoublingA d≤t) (ht : t≤filledDoublingT d+L)
    (hτ : 0<τ) (hR_eq : R=realizationArticleCutRadius τ)
    (hC : 0≤C) (hpole : |d|⁻¹≤C*|Real.log τ|)
    (hlog : 1≤|Real.log τ|) (hN : 0≤N) :
    holeNativeCorrectionPatchBound α δ L d t R N ≤
      holeNativeSourcePatchArticleRateConstant α δ L C * N * R *
        |Real.log τ|^43 := by
  let s : ℝ := |Real.log τ|
  let K : ℝ := 1+|Real.log (5/2)|
  let T : ℝ := 1+|Real.log R|
  let Q : ℝ := 25*holeResidualCorrectionRatePolynomialConstant α L+
    65*filledCorrectionPolynomialConstant α δ L*
      holeResidualSharpCompactConstant α
  have hs : 1≤s := hlog
  have hK : 0≤K := by dsimp [K]; positivity
  have hT : 0≤T := by dsimp [T]; positivity
  have hQ : 0≤Q := by
    dsimp [Q]
    positivity [holeResidualCorrectionRatePolynomialConstant_nonneg hα L,
      filledCorrectionPolynomialConstant_nonneg α hδ hδ1 L,
      holeResidualSharpCompactConstant_nonneg hα]
  have hF : 0≤filledNativePatchNormFactor :=
    filledNativePatchNormFactor_pos.le
  have hcut : T≤K*(1+s) := by
    dsimp [T,K,s]
    rw [hR_eq]
    exact articleCutRadius_log_le_tau_log hτ
  have hcut' : T≤2*K*s := by
    calc
      T≤K*(1+s) := hcut
      _≤K*(2*s) := mul_le_mul_of_nonneg_left (by linarith) hK
      _=2*K*s := by ring
  have hcutPow : T^2≤(2*K*s)^2 := by
    have hmul := mul_le_mul hcut' hcut' hT (by positivity [hK,hs])
    simpa only [pow_two] using hmul
  have hneckPow : (1/|d|)^41≤C^41*s^41 := by
    have hpow := pow_le_pow_left₀ (by positivity : 0≤|d|⁻¹)
      (by simpa [one_div,s] using hpole) 41
    simpa only [one_div,mul_pow] using hpow
  have hcoef := holeSourcePatchLogRateConstant_le_inverse_neck_pow
    hα hδ hδ1 hd0 hd ht0 ht
  have hR : 0≤R := by rw [hR_eq]; exact realizationArticleCutRadius_pos hτ |>.le
  have hsource := abs_holeCorrectionPatchBound_le_log_rate α δ L d t R 1 hR
  have hsource' : |holeCorrectionPatchBound α δ L d t R 1|≤
      Q*(1/|d|)^41*R*T^2 := by
    calc
      |holeCorrectionPatchBound α δ L d t R 1|≤
          holeSourcePatchLogRateConstant α δ L d t 1*R*T^2 := by
            simpa [T] using hsource
      _≤Q*(1/|d|)^41*R*T^2 := by
        calc
          holeSourcePatchLogRateConstant α δ L d t 1*R*T^2 =
              (holeSourcePatchLogRateConstant α δ L d t 1*R)*T^2 := by ring
          _≤(Q*(1/|d|)^41*R)*T^2 := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcoef hR) (sq_nonneg T)
          _=Q*(1/|d|)^41*R*T^2 := by ring
  have hcoeff : Q*(1/|d|)^41*T^2≤Q*(C^41*s^41)*(2*K*s)^2 := by
    calc
      Q*(1/|d|)^41*T^2≤Q*(C^41*s^41)*T^2 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hneckPow hQ) (sq_nonneg T)
      _≤Q*(C^41*s^41)*(2*K*s)^2 :=
        mul_le_mul_of_nonneg_left hcutPow (by positivity [hQ,hC])
  have hcoeffR : Q*(1/|d|)^41*R*T^2≤
      Q*(C^41*s^41)*(2*K*s)^2*R := by
    calc
      Q*(1/|d|)^41*R*T^2=(Q*(1/|d|)^41*T^2)*R := by ring
      _≤(Q*(C^41*s^41)*(2*K*s)^2)*R := mul_le_mul_of_nonneg_right hcoeff hR
      _=Q*(C^41*s^41)*(2*K*s)^2*R := by ring
  have hsourceN := mul_le_mul_of_nonneg_left hsource' hN
  have hsourceN' := mul_le_mul_of_nonneg_left hcoeffR hN
  rw [holeNativeCorrectionPatchBound_scale α δ L d t R N hN]
  have hbase : N*holeCorrectionPatchBound α δ L d t R 1≤
      N*|holeCorrectionPatchBound α δ L d t R 1| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) hN
  calc
    N*holeNativeCorrectionPatchBound α δ L d t R 1 =
        filledNativePatchNormFactor*
          (N*holeCorrectionPatchBound α δ L d t R 1) := by
      unfold holeNativeCorrectionPatchBound
      ring
    _≤filledNativePatchNormFactor*
        (N*|holeCorrectionPatchBound α δ L d t R 1|) :=
      mul_le_mul_of_nonneg_left hbase hF
    _≤filledNativePatchNormFactor*
        (N*(Q*(1/|d|)^41*R*T^2)) :=
      mul_le_mul_of_nonneg_left hsourceN hF
    _≤filledNativePatchNormFactor*
        (N*(Q*(C^41*s^41)*(2*K*s)^2*R)) :=
      mul_le_mul_of_nonneg_left hsourceN' hF
    _=holeNativeSourcePatchArticleRateConstant α δ L C*N*R*s^43 := by
      dsimp [holeNativeSourcePatchArticleRateConstant,Q,K,s]
      ring


end Steklov.Realization.Analytic
