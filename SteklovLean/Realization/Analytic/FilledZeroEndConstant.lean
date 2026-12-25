module

public import SteklovLean.Realization.Analytic.FilledZeroTail

@[expose] public section

/-! The explicit zero-mode end-constant integral in the proof of lem:filled.
The radial field is the literal formula from TeX line 391. No identification of a Robin solution with this integral is assumed. -/
noncomputable section
namespace Steklov.Realization.Analytic
open MeasureTheory Set

def filledRadialField (c d t₀ t : ℝ) : ℝ :=
  d+(2*c-d*(t-t₀))*Real.tanh t

theorem filledRadialField_div_shift {c d : ℝ} (hd : d≠0) (t₀ x : ℝ) :
    filledRadialField c d t₀ (t₀+x)/d =
      1+(2*c/d-x)*Real.tanh (t₀+x) := by
  unfold filledRadialField
  field_simp
  ring

theorem abs_filledRadialField_div_le {c d : ℝ} (hd : d≠0) (hc : |c|≤1)
    (t₀ : ℝ) {x : ℝ} (hx : 0≤x) :
    |filledRadialField c d t₀ (t₀+x)/d| ≤ (1+2/|d|)*(2+x) := by
  rw [filledRadialField_div_shift hd]
  have ht := (Real.abs_tanh_lt_one (t₀+x)).le
  have hp : |2*c/d|≤2/|d| := by
    rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hn : 2*|c|≤2 := by linarith
    exact div_le_div_of_nonneg_right hn (abs_nonneg d)
  have hs : |2*c/d-x| ≤ 2/|d|+x :=
    (abs_sub _ _).trans (by rw [abs_of_nonneg hx]; linarith only [hp])
  have hm := mul_le_mul hs ht (abs_nonneg _) (by positivity : 0≤2/|d|+x)
  have ha := abs_add_le (1:ℝ) ((2*c/d-x)*Real.tanh (t₀+x))
  rw [abs_one,abs_mul] at ha
  have hr : 0≤2/|d| := by positivity
  nlinarith only [ha,hm,hx,hr]

def filledZeroEndConstant (c d t₀ : ℝ) (q : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ in Ioi 0, (filledRadialField c d t₀ (t₀+x)/d)*q (t₀+x)

theorem filledZeroEndConstant_bound {c d δ A t₀ : ℝ} (hd : d≠0) (hc : |c|≤1)
    (hδ : 0<δ) (hA : 0≤A) (q : ℝ → ℝ) (hq : Continuous q)
    (hdecay : ∀ x : ℝ, 0≤x → |q (t₀+x)|≤A*Real.exp (-δ*(t₀+x))) :
    IntegrableOn (fun x => (filledRadialField c d t₀ (t₀+x)/d)*q (t₀+x)) (Ioi 0) ∧
    |filledZeroEndConstant c d t₀ q| ≤
      ((1+2/|d|)*A*Real.exp (-δ*t₀))*(2/δ+1/δ^2) := by
  have hb (x : ℝ) (hx : 0≤x) :
      ‖(filledRadialField c d t₀ (t₀+x)/d)*q (t₀+x)‖ ≤
        ((1+2/|d|)*A*Real.exp (-δ*t₀))*((2+x)*Real.exp (-δ*x)) := by
    rw [Real.norm_eq_abs,abs_mul]
    have h := mul_le_mul (abs_filledRadialField_div_le hd hc t₀ hx) (hdecay x hx)
      (abs_nonneg _) (by positivity : 0≤(1+2/|d|)*(2+x))
    refine h.trans_eq ?_
    rw [show -δ*(t₀+x)=(-δ*t₀)+(-δ*x) by ring,Real.exp_add]
    ring
  have hg := (integrable_filledTailMajorant hδ).const_mul ((1+2/|d|)*A*Real.exp (-δ*t₀))
  have ht : Continuous Real.tanh := by
    have h := Real.continuous_sinh.div Real.continuous_cosh (fun x => (Real.cosh_pos x).ne')
    exact h.congr (fun x => (Real.tanh_eq_sinh_div_cosh (x := x)).symm)
  have hcont : Continuous (fun x => (filledRadialField c d t₀ (t₀+x)/d)*q (t₀+x)) := by
    unfold filledRadialField
    fun_prop
  have ha := (ae_restrict_mem (μ := volume) measurableSet_Ioi).mono (fun x hx => hb x hx.le)
  refine ⟨hg.mono' hcont.aestronglyMeasurable ha,?_⟩
  have hn := norm_integral_le_of_norm_le hg ha
  rw [integral_const_mul,integral_filledTailMajorant hδ,Real.norm_eq_abs] at hn
  exact hn

theorem filledRadialField_tail_identity (c d t₀ t x : ℝ) :
    filledRadialField c d t₀ t*Real.tanh (t+x)-
      Real.tanh t*filledRadialField c d t₀ (t+x) = d*filledZeroTailKernel t x := by
  unfold filledRadialField filledZeroTailKernel
  ring

theorem filledZeroEndConstant_uniform_d_bound {c d δ A t₀ : ℝ} (hd : d≠0) (hc : |c|≤1)
    (hδ : 0<δ) (hA : 0≤A) (ht₀ : 0≤t₀) (q : ℝ → ℝ) (hq : Continuous q)
    (hdecay : ∀ x : ℝ, 0≤x → |q (t₀+x)|≤A*Real.exp (-δ*(t₀+x))) :
    |filledZeroEndConstant c d t₀ q| ≤
      (2*(2/δ+1/δ^2))*(1+|d|⁻¹)*A := by
  have h := (filledZeroEndConstant_bound hd hc hδ hA q hq hdecay).2
  have he : Real.exp (-δ*t₀)≤1 := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg hδ.le ht₀]
  have hb : 0≤2/δ+1/δ^2 := by positivity
  have hm := mul_le_mul_of_nonneg_right he
    (show 0≤((1+2/|d|)*A)*(2/δ+1/δ^2) by positivity)
  have hc' : 1+2/|d| ≤ 2*(1+|d|⁻¹) := by simp only [div_eq_mul_inv]; linarith
  have hm' := mul_le_mul_of_nonneg_right hc' (mul_nonneg hA hb)
  nlinarith only [h,hm,hm']

end Steklov.Realization.Analytic
