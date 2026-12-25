module

public import SteklovLean.Realization.Analytic.FilledDoublingParameters
public import SteklovLean.Realization.Analytic.FilledFirstGreenBound
public import SteklovLean.Realization.Analytic.FilledReflectedLogBound
public import SteklovLean.Realization.Analytic.FilledZeroGreenCoefficient

@[expose] public section

/-! The literal full Fourier kernel of the pinned article, including zero
and first modes and its factor 1/(2*pi). Identification with the inverse
integral operator is a separate obligation. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Holder Neck

def filledFullGreenKernel (c d a t s : ℝ) (θ φ : AddCircle (2*Real.pi)) : ℝ :=
  (filledZeroGreen c d a t s+
    2*filledFirstGreen c a t s*circleCosine (2*Real.pi) 1 (θ-φ)+
    2*(∑' n : ℕ, filledHigherGreen ((n+2 : ℕ) : ℝ) c d a t s*
      circleCosine (2*Real.pi) (n+2) (θ-φ)))/(2*Real.pi)

theorem abs_firstGreen_cosine_le_seven {c a t s : ℝ}
    (hc : 1/2≤c) (ha : 0≤a) (hw : zeroField a=c) (ht : a≤t) (hs : a≤s)
    (θ φ : AddCircle (2*Real.pi)) :
    |filledFirstGreen c a t s*circleCosine (2*Real.pi) 1 (θ-φ)|≤7 := by
  rw [abs_mul]
  have hm := mul_le_mul_of_nonneg_left (abs_circleCosine_le_one (2*Real.pi) 1 (θ-φ))
    (abs_nonneg (filledFirstGreen c a t s))
  rw [mul_one] at hm
  have hg := abs_filledFirstGreen_bound hc ha hw ht hs
  have he : Real.exp (-|t-s|)≤1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg (t-s)])
  linarith

theorem abs_filledFullGreenKernel_log_bound {c d a t s : ℝ}
    (hc : 1/2≤c) (hc1 : c≤1) (hd0 : FilledPole d) (hd : d≤1/2)
    (ha : 0≤a) (hw : zeroField a=c) (ht : a≤t) (hs : a≤s) (hts : t≠s)
    (θ φ : AddCircle (2*Real.pi)) :
    |filledFullGreenKernel c d a t s θ φ|≤
      (1+2/|d|+(min t s-a)+14+
        2*((∑' n : ℕ, 14/((n+2 : ℕ) : ℝ)^2)+
          |Real.log (dist (t,θ) (s,φ))|+Real.log (Real.exp 1+Real.pi)+Real.log 2+1))/(2*Real.pi) := by
  have hcabs : |c|≤1 := abs_le.mpr ⟨by linarith,hc1⟩
  have h0 := abs_filledZeroGreen_nonzero_pole_bound hd0.ne' hcabs ht hs
  have h1 := abs_firstGreen_cosine_le_seven hc ha hw ht hs θ φ
  have hH := abs_tsum_filledHigherGreen_global_quotient_log_bound hc hc1 hd ht hs hts θ φ
  have htri1 := abs_add_le (filledZeroGreen c d a t s)
    (2*filledFirstGreen c a t s*circleCosine (2*Real.pi) 1 (θ-φ))
  have htri2 := abs_add_le
    (filledZeroGreen c d a t s+2*filledFirstGreen c a t s*circleCosine (2*Real.pi) 1 (θ-φ))
    (2*(∑' n : ℕ, filledHigherGreen ((n+2 : ℕ) : ℝ) c d a t s*
      circleCosine (2*Real.pi) (n+2) (θ-φ)))
  rw [show 2*filledFirstGreen c a t s*circleCosine (2*Real.pi) 1 (θ-φ)=
    2*(filledFirstGreen c a t s*circleCosine (2*Real.pi) 1 (θ-φ)) by ring,
    abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<2)] at htri1
  rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<2)] at htri2
  unfold filledFullGreenKernel
  rw [abs_div,abs_of_pos (by positivity : 0<2*Real.pi)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [mul_assoc] at htri1 htri2 ⊢
  linarith

theorem abs_filledDoublingFullGreenKernel_log_bound {d t s : ℝ}
    (hd0 : FilledPole d) (hd : d≤1/2) (ht : filledDoublingA d≤t) (hs : filledDoublingA d≤s)
    (hts : t≠s) (θ φ : AddCircle (2*Real.pi)) :
    |filledFullGreenKernel (filledDoublingC d) d (filledDoublingA d) t s θ φ|≤
      (1+2/|d|+(min t s-filledDoublingA d)+14+
        2*((∑' n : ℕ, 14/((n+2 : ℕ) : ℝ)^2)+
          |Real.log (dist (t,θ) (s,φ))|+Real.log (Real.exp 1+Real.pi)+Real.log 2+1))/(2*Real.pi) :=
  abs_filledFullGreenKernel_log_bound (filledDoublingC_lower hd)
    ((filledDoublingC_upper hd0.le).trans (by norm_num)) hd0 hd (filledDoublingA_nonneg hd)
    (zeroField_filledDoublingA hd0.le hd) ht hs hts θ φ


theorem abs_filledDoublingFullGreenKernel_source_strip_bound {d t s L : ℝ}
    (hd0 : FilledPole d) (hd : d≤1/2) (ht : filledDoublingA d≤t) (hs : filledDoublingA d≤s)
    (hsU : s≤filledDoublingA d+L) (hts : t≠s) (θ φ : AddCircle (2*Real.pi)) :
    |filledFullGreenKernel (filledDoublingC d) d (filledDoublingA d) t s θ φ|≤
      (15+2/|d|+L+
        2*((∑' n : ℕ, 14/((n+2 : ℕ) : ℝ)^2)+
          |Real.log (dist (t,θ) (s,φ))|+Real.log (Real.exp 1+Real.pi)+Real.log 2+1))/(2*Real.pi) := by
  apply (abs_filledDoublingFullGreenKernel_log_bound hd0 hd ht hs hts θ φ).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [min_le_right t s]

end Steklov.Realization.Analytic
