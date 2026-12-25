module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.TransferInstance
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.PSeries
public import SteklovLean.Realization.Analytic.FilledHigherGreenRemainder
public import SteklovLean.Realization.Analytic.Holder.CircleProjection

@[expose] public section

/-! The actual high-mode Green correction is an absolutely summable,
uniformly bounded continuous angular kernel, including the radial diagonal.
The logarithmic flat leading kernel and inverse representation remain separate. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck

def filledGreenRemainderCoefficient (k c d a t s : ℝ) : ℝ :=
  filledHigherGreen k c d a t s+
    (Real.exp (-k*|t-s|)+Real.exp (-k*(t+s-2*a)))/(2*k)

theorem abs_filledGreenRemainderCoefficient_le {k c d a t s : ℝ}
    (hk : 2≤k) (hc : 1/2≤c) (hc1 : c≤1) (hd : d≤1/2)
    (ht : a≤t) (hs : a≤s) :
    |filledGreenRemainderCoefficient k c d a t s|≤14/k^2 := by
  have hk0 : 0≤k := by linarith
  have hE : Real.exp (-k*|t-s|)≤1 := Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (t-s)])
  have hF : Real.exp (-k*(t+s-2*a))≤1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h := abs_filledHigherGreen_flat_remainder hk hc hc1 hd a t s
  change |filledGreenRemainderCoefficient k c d a t s|≤_ at h
  have hm := mul_le_mul_of_nonneg_left (show Real.exp (-k*|t-s|)+Real.exp (-k*(t+s-2*a))≤2 by linarith)
    (show 0≤7/k^2 by positivity)
  exact h.trans (hm.trans_eq (by ring))

def filledGreenAngularRemainderTerm (c d a t s : ℝ) (n : ℕ)
    (θ : AddCircle (2*Real.pi)) : ℝ :=
  filledGreenRemainderCoefficient ((n+2 : ℕ) : ℝ) c d a t s*
    circleCosine (2*Real.pi) (n+2) θ

def filledGreenAngularRemainder (c d a t s : ℝ) (θ : AddCircle (2*Real.pi)) : ℝ :=
  ∑' n : ℕ, filledGreenAngularRemainderTerm c d a t s n θ

theorem summable_filledGreenRemainderMajorant :
    Summable (fun n : ℕ => 14/((n+2 : ℕ) : ℝ)^2) := by
  simpa only [mul_one_div] using
    ((summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))).mul_left (14 : ℝ)

theorem filledGreenAngularRemainder_term_bound {c d a t s : ℝ}
    (hc : 1/2≤c) (hc1 : c≤1) (hd : d≤1/2) (ht : a≤t) (hs : a≤s)
    (n : ℕ) (θ : AddCircle (2*Real.pi)) :
    ‖filledGreenRemainderCoefficient ((n+2 : ℕ) : ℝ) c d a t s*
      circleCosine (2*Real.pi) (n+2) θ‖≤14/((n+2 : ℕ) : ℝ)^2 := by
  rw [Real.norm_eq_abs,abs_mul]
  exact (mul_le_mul_of_nonneg_left (abs_circleCosine_le_one _ _ θ) (abs_nonneg _)).trans
    (by simpa only [mul_one] using (abs_filledGreenRemainderCoefficient_le
      (by exact_mod_cast (show 2≤n+2 by omega)) hc hc1 hd ht hs))

theorem summable_norm_filledGreenAngularRemainder {c d a t s : ℝ}
    (hc : 1/2≤c) (hc1 : c≤1) (hd : d≤1/2) (ht : a≤t) (hs : a≤s)
    (θ : AddCircle (2*Real.pi)) :
    Summable (fun n : ℕ => ‖filledGreenRemainderCoefficient ((n+2 : ℕ) : ℝ) c d a t s*
      circleCosine (2*Real.pi) (n+2) θ‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => filledGreenAngularRemainder_term_bound hc hc1 hd ht hs n θ)
    summable_filledGreenRemainderMajorant


theorem abs_filledGreenAngularRemainder_le {c d a t s : ℝ}
    (hc : 1/2≤c) (hc1 : c≤1) (hd : d≤1/2) (ht : a≤t) (hs : a≤s)
    (θ : AddCircle (2*Real.pi)) :
    |filledGreenAngularRemainder c d a t s θ|≤∑' n : ℕ, 14/((n+2 : ℕ) : ℝ)^2 := by
  exact tsum_of_norm_bounded summable_filledGreenRemainderMajorant.hasSum
    (fun n => filledGreenAngularRemainder_term_bound hc hc1 hd ht hs n θ)


theorem continuous_filledGreenRemainderCoefficient (k c d a : ℝ) :
    Continuous (fun p : ℝ×ℝ => filledGreenRemainderCoefficient k c d a p.1 p.2) := by
  have hz : Continuous zeroField := continuous_iff_continuousAt.mpr
    (fun x => (hasDerivAt_zeroField x).continuousAt)
  have hmin := hz.comp (continuous_fst.min continuous_snd : Continuous (fun p : ℝ×ℝ => min p.1 p.2))
  have hmax := hz.comp (continuous_fst.max continuous_snd : Continuous (fun p : ℝ×ℝ => max p.1 p.2))
  have ht := hz.comp (continuous_fst : Continuous (fun p : ℝ×ℝ => p.1))
  have hs := hz.comp (continuous_snd : Continuous (fun p : ℝ×ℝ => p.2))
  unfold filledGreenRemainderCoefficient filledHigherGreen
  fun_prop

theorem continuous_filledGreenAngularRemainder_joint {c d a : ℝ}
    (hc : 1/2≤c) (hc1 : c≤1) (hd : d≤1/2) :
    Continuous (fun p : (Set.Ici a×Set.Ici a)×AddCircle (2*Real.pi) =>
      filledGreenAngularRemainder c d a p.1.1.val p.1.2.val p.2) := by
  have hcont (n : ℕ) : Continuous (fun p : (Set.Ici a×Set.Ici a)×AddCircle (2*Real.pi) =>
      filledGreenRemainderCoefficient ((n+2 : ℕ) : ℝ) c d a p.1.1.val p.1.2.val*
        circleCosine (2*Real.pi) (n+2) p.2) :=
    ((continuous_filledGreenRemainderCoefficient ((n+2 : ℕ) : ℝ) c d a).comp
      (show Continuous (fun p : (Set.Ici a×Set.Ici a)×AddCircle (2*Real.pi) =>
        (p.1.1.val,p.1.2.val)) by fun_prop)).mul
      ((continuous_circleCosine _ _).comp continuous_snd)
  exact continuous_tsum hcont summable_filledGreenRemainderMajorant
    (fun n p => filledGreenAngularRemainder_term_bound hc hc1 hd p.1.1.property p.1.2.property n p.2)

end Steklov.Realization.Analytic
