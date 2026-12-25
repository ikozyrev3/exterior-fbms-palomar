module

public import SteklovLean.Realization.Analytic.HoleResidualClosedSupport

@[expose] public section

/-! The actual fixed-cutoff logarithmic pole profile. It is independent
of the later cut radius; its normalized inner conormal is exactly -1. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Set

def logPoleRadialSeed (r : ℝ) : ℝ := filledRadialCutoffDerivative 0 r*Real.log r

def logPoleRadialFirst (r : ℝ) : ℝ :=
  filledRadialCutoffDerivative 1 r*Real.log r+filledRadialCutoffDerivative 0 r/r

def logPoleRadialFlatResidual (r : ℝ) : ℝ :=
  (filledRadialCutoffDerivative 2 r+filledRadialCutoffDerivative 1 r/r)*Real.log r+
    2*filledRadialCutoffDerivative 1 r/r

theorem logPoleRadialSeed_hasDerivAt {r : ℝ} (hr : 0<r) :
    HasDerivAt logPoleRadialSeed (logPoleRadialFirst r) r := by
  have h := (filledRadialCutoffDerivative_hasDerivAt 0 r).mul (Real.hasDerivAt_log hr.ne')
  exact h.congr_deriv (by simp only [Nat.zero_add,logPoleRadialFirst]; ring)

theorem logPoleRadialSeed_hasSecondDerivAt {r : ℝ} (hr : 0<r) :
    HasDerivAt (deriv logPoleRadialSeed)
      (filledRadialCutoffDerivative 2 r*Real.log r+2*filledRadialCutoffDerivative 1 r/r-
        filledRadialCutoffDerivative 0 r/r^2) r := by
  have hi : HasDerivAt (fun x : ℝ ↦ 1/x) (-1/r^2) r := by
    simpa only [one_div,neg_div,div_pow,one_pow] using hasDerivAt_inv hr.ne'
  have h := hasSecondDerivAt_product_fields hr (filledRadialCutoffDerivative 0)
    (filledRadialCutoffDerivative 1) Real.log (fun x ↦ 1/x)
    (fun s _ ↦ filledRadialCutoffDerivative_hasDerivAt 0 s)
    (fun s hs ↦ by simpa only [one_div] using Real.hasDerivAt_log hs.ne') (filledRadialCutoffDerivative_hasDerivAt 1 r) hi
  exact h.congr_deriv (by ring)

theorem logPoleRadialSeed_flat_residual {r : ℝ} (hr : 0<r) :
    deriv (deriv logPoleRadialSeed) r+deriv logPoleRadialSeed r/r=logPoleRadialFlatResidual r := by
  rw [(logPoleRadialSeed_hasSecondDerivAt hr).deriv,(logPoleRadialSeed_hasDerivAt hr).deriv]
  unfold logPoleRadialFirst logPoleRadialFlatResidual
  field_simp
  <;> ring

theorem contDiffAt_logPoleRadialSeed {r : ℝ} (hr : 0<r) : ContDiffAt ℝ 2 logPoleRadialSeed r := by
  change ContDiffAt ℝ 2 (fun x ↦ filledRadialCutoffProfile x*Real.log x) r
  exact (filledRadialCutoffProfile.contDiff.contDiffAt).mul (contDiffAt_id.log hr.ne')

theorem logPoleRadialSeed_inner {r : ℝ} (hr : 0<r) (hr1 : r<1) :
    logPoleRadialSeed r=Real.log r ∧ logPoleRadialFirst r=1/r ∧ logPoleRadialFlatResidual r=0 := by
  have ha : |r|<1 := by rw [abs_of_pos hr]; exact hr1
  have h0 : filledRadialCutoffDerivative 0 r=1 := by
    change filledRadialCutoffProfile r=1
    apply filledRadialCutoffProfile.one_of_mem_closedBall
    simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero,filledRadialCutoffProfile] using ha.le
  simp only [logPoleRadialSeed,logPoleRadialFirst,logPoleRadialFlatResidual,h0,
    filledRadialCutoffDerivative_zero_inside ha 1 (by norm_num),
    filledRadialCutoffDerivative_zero_inside ha 2 (by norm_num),zero_mul,mul_zero,zero_div,zero_add,one_mul,add_zero,and_self]


theorem logPoleRadialSeed_zero_outer {r : ℝ} (hr : 2≤r) :
    logPoleRadialSeed r=0 ∧ logPoleRadialFirst r=0 ∧ logPoleRadialFlatResidual r=0 := by
  simp only [logPoleRadialSeed,logPoleRadialFirst,logPoleRadialFlatResidual,
    filledRadialCutoffDerivative_zero_closed_exterior hr,zero_mul,mul_zero,zero_div,zero_add,and_self]

end Steklov.Realization.Analytic
