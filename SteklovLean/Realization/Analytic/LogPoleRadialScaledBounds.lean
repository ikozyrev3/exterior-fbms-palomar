module

public import SteklovLean.Realization.Analytic.LogPoleTransitionIndependence

@[expose] public section

/-! Joint scaled Holder estimates for the ACTUAL radial residual factors.
The flat residual has no radius loss;value and first derivative cost at most
one inverse radius. Constants below are independent of R and geometry. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder

theorem scaledNorm_logPoleClippedLogSource_le {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) :
    sourceScaledHolderNorm R (logPoleClippedLogSource hα1 hR hR1) ≤ 3*(1+Real.log 2)/R := by
  have h := scaledNorm_scaledBoundedLipschitzHolderSource_le hα1
    ⟨fun z : ℂ => Real.log (logPoleClippedRadius R z),
      (logPoleClippedRadius_continuous R).log
        (fun z => (hR.trans_le (logPoleClippedRadius_lower R z)).ne')⟩
    (1/R+Real.log 2) (1/R) R hR (by positivity) (logPoleClippedLog_bound hR hR1)
    (by positivity) (logPoleClippedLog_lipschitz hR)
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hinv : 1 ≤ 1/R := (le_div_iff₀ hR).mpr (by simpa only [one_mul] using hR1)
  have he : (1/R)*R = 1 := div_mul_cancel₀ _ hR.ne'
  have hm : max (2*(1/R+Real.log 2)) ((1/R)*R) = 2*(1/R+Real.log 2) :=
    max_eq_left (by rw [he]; linarith)
  have hs : 1/R+Real.log 2+max (2*(1/R+Real.log 2)) ((1/R)*R) ≤ 3*(1+Real.log 2)/R := by
    rw [hm]
    apply (le_div_iff₀ hR).mpr
    have hmul := mul_le_mul_of_nonneg_left hR1 hlog
    nlinarith only [he,hmul]
  exact h.trans hs

theorem scaledNorm_logPoleJointValueSource_le {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) :
    sourceScaledHolderNorm R (logPoleJointValueSource hα1 hR hR1) ≤
      (6*‖logPoleJointCutoffSource hα1 0‖*(1+Real.log 2))/R := by
  have hc := sourceScaledHolderNorm_le_two_norm hR.le hR1 (logPoleJointCutoffSource hα1 0)
  have hl := scaledNorm_logPoleClippedLogSource_le hα1 hR hR1
  have hln : 0 ≤ sourceScaledHolderNorm R (logPoleClippedLogSource hα1 hR hR1) := by
    rw [sourceScaledHolderNorm_eq]; positivity
  exact (sourceScaledHolderNorm_sourceProduct_le hR.le _ _).trans
    ((mul_le_mul hc hl hln (by positivity)).trans_eq (by ring))

theorem scaledNorm_logPoleJointFirstSource_le {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) :
    sourceScaledHolderNorm R (logPoleJointFirstSource hα1 hR hR1) ≤
      (2*‖sourceProduct (logPoleJointCutoffSource hα1 1)
          (logPoleClippedLogSource hα1 (by norm_num : (0 : ℝ) < 1) le_rfl)‖+
        6*‖logPoleJointCutoffSource hα1 0‖)/R := by
  let T := sourceProduct (logPoleJointCutoffSource hα1 1)
    (logPoleClippedLogSource hα1 (by norm_num : (0 : ℝ) < 1) le_rfl)
  have ht := sourceScaledHolderNorm_le_two_norm hR.le hR1 T
  have hc := sourceScaledHolderNorm_le_two_norm hR.le hR1 (logPoleJointCutoffSource hα1 0)
  have hi := scaledNorm_logPoleClippedInverseSource_le hα1 hR
  have hin : 0 ≤ sourceScaledHolderNorm R (logPoleClippedInverseSource hα1 hR) := by
    rw [sourceScaledHolderNorm_eq]; positivity
  have hp : sourceScaledHolderNorm R (sourceProduct (logPoleJointCutoffSource hα1 0)
      (logPoleClippedInverseSource hα1 hR)) ≤ (6*‖logPoleJointCutoffSource hα1 0‖)/R :=
    (sourceScaledHolderNorm_sourceProduct_le hR.le _ _).trans
      ((mul_le_mul hc hi hin (by positivity)).trans_eq (by ring))
  have hs : sourceScaledHolderNorm R (logPoleJointFirstSource hα1 hR hR1) ≤
      2*‖T‖+(6*‖logPoleJointCutoffSource hα1 0‖)/R := by
    change sourceScaledHolderNorm R (_+_) ≤ _
    rw [logPoleTransitionSource_eq_unit hα1 hR hR1]
    exact (sourceScaledHolderNorm_add_le hR.le _ _).trans (add_le_add ht hp)
  have halg (a b r : ℝ) (ha : 0 ≤ a) (hr : 0 < r) (hr1 : r ≤ 1) :
      a+b/r ≤ (a+b)/r := by
    apply (le_div_iff₀ hr).mpr
    have he : (a+b/r)*r = a*r+b := by field_simp
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_left hr1 ha]
  exact hs.trans (halg _ _ _ (by positivity) hR hR1)

end Steklov.Realization.Analytic
