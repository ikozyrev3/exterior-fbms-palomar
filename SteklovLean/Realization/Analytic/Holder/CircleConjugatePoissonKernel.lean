module

public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonAngularKernel

@[expose] public section

/-! # The genuine conjugate Poisson kernel and its actual derivatives -/
noncomputable section
open scoped ComplexConjugate
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory
local instance localInstance_353f0298_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def circleConjugatePoissonKernel (r : ℝ) (θ : AddCircle (2 * Real.pi)) : ℝ :=
  (2*r * circleSine (2 * Real.pi) 1 θ) / circlePoissonDenominator r θ

theorem continuous_circleConjugatePoissonKernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (circleConjugatePoissonKernel r) := by
  have hD : Continuous (fun θ : AddCircle (2 * Real.pi) => circlePoissonDenominator r θ) :=
    continuous_circlePoissonDenominator.comp (continuous_const.prodMk continuous_id)
  exact (continuous_const.mul (continuous_circleSine (2 * Real.pi) 1)).div hD
    (fun θ => ne_of_gt (circlePoissonDenominator_pos hr0 hr1 θ))

theorem hasDerivAt_circleConjugatePoissonKernel_angle {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (t : ℝ) :
    HasDerivAt (fun x : ℝ => circleConjugatePoissonKernel r (x : AddCircle (2 * Real.pi)))
      (r * circlePoissonRadialKernel r (t : AddCircle (2 * Real.pi))) t := by
  have hs : HasDerivAt (fun x : ℝ => circleSine (2 * Real.pi) 1 (x : AddCircle (2 * Real.pi)))
      (circleCosine (2 * Real.pi) 1 (t : AddCircle (2 * Real.pi))) t := by
    simpa only [Int.cast_one, one_mul] using Neck.hasDerivAt_unitCircleSine 1 t
  have h := (hs.const_mul (2*r)).div (hasDerivAt_circlePoissonDenominator_angle r t)
    (ne_of_gt (circlePoissonDenominator_pos hr0 hr1 (t : AddCircle (2 * Real.pi))))
  convert! h using 1
  rw [circlePoissonRadialKernel_simplified]
  have hD := ne_of_gt (circlePoissonDenominator_pos hr0 hr1 (t : AddCircle (2 * Real.pi)))
  have hu := circleCosine_sq_add_circleSine_sq (t : AddCircle (2 * Real.pi))
  field_simp
  unfold circlePoissonDenominator
  linear_combination 4*r^2 * hu


theorem circleConjugatePoissonKernel_neg (r : ℝ) (θ : AddCircle (2 * Real.pi)) :
    circleConjugatePoissonKernel r (-θ) = -circleConjugatePoissonKernel r θ := by
  have hf : (fourier 1 (-θ) : ℂ) = conj (fourier 1 θ) := by
    change (AddCircle.toCircle (1 • (-θ)) : ℂ) = _
    rw [smul_neg]
    exact fourier_neg'
  unfold circleConjugatePoissonKernel circlePoissonDenominator circleCosine circleSine
  rw [hf]
  simp only [Complex.conj_re, Complex.conj_im]
  ring

theorem integral_circleConjugatePoissonKernel (r : ℝ) :
    (∫ y, circleConjugatePoissonKernel r y ∂AddCircle.haarAddCircle) = 0 := by
  have h := integral_neg_eq_self (circleConjugatePoissonKernel r) AddCircle.haarAddCircle
  simp_rw [circleConjugatePoissonKernel_neg] at h
  rw [integral_neg] at h
  linarith

theorem circlePoissonDenominator_chord (r : ℝ) (θ : AddCircle (2 * Real.pi)) :
    circlePoissonDenominator r θ = (1-r)^2 + r * ‖(fourier 1 θ : ℂ) - 1‖^2 := by
  have hc : ‖(fourier 1 θ : ℂ) - 1‖^2 = circlePoissonDenominator 1 θ :=
    (circlePoissonDenominator_eq_norm (1 : ℝ) θ).symm
  rw [hc]
  unfold circlePoissonDenominator
  ring

theorem circlePoissonDenominator_pos_of_chord {r : ℝ} (hr : 0 < r)
    (θ : AddCircle (2 * Real.pi)) (hθ : (fourier 1 θ : ℂ) ≠ 1) :
    0 < circlePoissonDenominator r θ := by
  rw [circlePoissonDenominator_chord]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hr
    (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hθ))))

/-- A genuine radius-uniform singular majorant, away from the identity
character. It is independent of the distance of r from the boundary. -/
theorem abs_circleConjugatePoissonKernel_le_chord_of_pos {r : ℝ} (hr0 : 0 < r)
    (θ : AddCircle (2 * Real.pi)) (hθ : (fourier 1 θ : ℂ) ≠ 1) :
    |circleConjugatePoissonKernel r θ| ≤ 2 / ‖(fourier 1 θ : ℂ) - 1‖ := by
  have hd : 0 < ‖(fourier 1 θ : ℂ) - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hθ)
  have hD := circlePoissonDenominator_pos_of_chord hr0 θ hθ
  have hs : |circleSine (2 * Real.pi) 1 θ| ≤ ‖(fourier 1 θ : ℂ) - 1‖ := by
    simpa only [Complex.sub_im, Complex.one_im, sub_zero, circleSine] using
      Complex.abs_im_le_norm ((fourier 1 θ : ℂ) - 1)
  have hb : r * ‖(fourier 1 θ : ℂ) - 1‖^2 ≤ circlePoissonDenominator r θ := by
    rw [circlePoissonDenominator_chord]
    exact le_add_of_nonneg_left (sq_nonneg (1-r))
  unfold circleConjugatePoissonKernel
  rw [abs_div, abs_of_pos hD, abs_mul, abs_of_pos (show 0 < 2*r by positivity)]
  apply (div_le_div_iff₀ hD hd).mpr
  calc
    (2*r * |circleSine (2 * Real.pi) 1 θ|) * ‖(fourier 1 θ : ℂ) - 1‖ ≤
        (2*r * ‖(fourier 1 θ : ℂ) - 1‖) * ‖(fourier 1 θ : ℂ) - 1‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) hd.le
    _ = 2 * (r * ‖(fourier 1 θ : ℂ) - 1‖^2) := by ring
    _ ≤ 2 * circlePoissonDenominator r θ := mul_le_mul_of_nonneg_left hb (by norm_num)


theorem continuous_circleConjugatePoissonKernel_off_character
    (θ : AddCircle (2 * Real.pi)) (hθ : (fourier 1 θ : ℂ) ≠ 1) :
    Continuous (fun r : Set.Ioi (0 : ℝ) => circleConjugatePoissonKernel r.val θ) := by
  have hD : Continuous (fun r : Set.Ioi (0 : ℝ) => circlePoissonDenominator r.val θ) :=
    continuous_circlePoissonDenominator.comp (continuous_subtype_val.prodMk continuous_const)
  exact ((continuous_const.mul continuous_subtype_val).mul continuous_const).div hD
    (fun r => ne_of_gt (circlePoissonDenominator_pos_of_chord r.property θ hθ))


end Steklov.Realization.Analytic.Holder
