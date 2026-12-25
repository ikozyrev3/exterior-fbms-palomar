module

public import SteklovLean.Realization.Analytic.Holder.CircleSynthesis

@[expose] public section

/-! # Exact low/high Fourier splitting of continuous real circle data
The low part consists of the actual mean and first cosine/sine readings. Its
Fourier coefficients are computed explicitly; the high part removes exactly
0,±1. No Fourier series summability is required of the original function.
-/

open scoped ComplexConjugate
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory
variable (T : ℝ) [Fact (0 < T)]

def circleMean (f : AddCircle T → ℝ) : ℝ := ∫ θ, f θ ∂AddCircle.haarAddCircle

def circleLowPart (f : AddCircle T → ℝ) (θ : AddCircle T) : ℝ :=
  circleMean T f + 2 * (fourierCoeff (fun x => (f x : ℂ)) 1).re * circleCosine T 1 θ +
    (-2 * (fourierCoeff (fun x => (f x : ℂ)) 1).im) * circleSine T 1 θ

def circleHighPart (f : AddCircle T → ℝ) (θ : AddCircle T) : ℝ := f θ - circleLowPart T f θ

theorem continuous_circleLowPart (f : AddCircle T → ℝ) : Continuous (circleLowPart T f) :=
  (continuous_const.add ((continuous_circleCosine T 1).const_mul _)).add
    ((continuous_circleSine T 1).const_mul _)

theorem continuous_circleHighPart {f : AddCircle T → ℝ} (hf : Continuous f) :
    Continuous (circleHighPart T f) := hf.sub (continuous_circleLowPart T f)

theorem fourierCoeff_real_zero (f : AddCircle T → ℝ) :
    fourierCoeff (fun θ => (f θ : ℂ)) 0 = (circleMean T f : ℂ) := by
  simp only [fourierCoeff, neg_zero, fourier_zero, one_smul, circleMean, integral_complex_ofReal]

theorem fourierCoeff_real_const (a : ℝ) (m : ℤ) :
    fourierCoeff (fun _ : AddCircle T => (a : ℂ)) m = (a : ℂ) * (if m = 0 then 1 else 0) := by
  have heq : (fun _ : AddCircle T => (a : ℂ)) = fun θ => (a : ℂ) * fourier 0 θ := by
    funext θ
    simp only [fourier_zero, mul_one]
  rw [heq, fourierCoeff.const_mul, fourierCoeff_fourier]
  simp only [Pi.single_apply]

theorem fourierCoeff_circleLowPart (f : AddCircle T → ℝ) (m : ℤ) :
    fourierCoeff (fun θ => (circleLowPart T f θ : ℂ)) m =
      (circleMean T f : ℂ) * (if m = 0 then 1 else 0) +
      fourierCoeff (fun θ => (f θ : ℂ)) 1 * (if m = 1 then 1 else 0) +
      conj (fourierCoeff (fun θ => (f θ : ℂ)) 1) * (if m = -1 then 1 else 0) := by
  let z := fourierCoeff (fun θ => (f θ : ℂ)) 1
  let pair := fun θ : AddCircle T => ((2 * z.re * circleCosine T 1 θ + (-2 * z.im) * circleSine T 1 θ : ℝ) : ℂ)
  have hp : Continuous pair := Complex.continuous_ofReal.comp
    (((continuous_circleCosine T 1).const_mul _).add ((continuous_circleSine T 1).const_mul _))
  have heq : (fun θ => (circleLowPart T f θ : ℂ)) = (fun _ => (circleMean T f : ℂ)) + pair := by
    funext θ
    dsimp [circleLowPart, pair, z]
    push_cast
    ring
  have hi := hp.integrable_of_hasCompactSupport (μ := AddCircle.haarAddCircle) (HasCompactSupport.of_compactSpace _)
  rw [heq, fourierCoeff.add (integrable_const _) hi]
  change fourierCoeff (fun _ : AddCircle T => (circleMean T f : ℂ)) m + fourierCoeff pair m = _
  rw [fourierCoeff_real_const]
  have hpair := fourierCoeff_real_mode_pair T 1 m (2 * z.re) (-2 * z.im)
  have hpos : (((2 * z.re : ℝ) : ℂ) - Complex.I * ((-2 * z.im : ℝ) : ℂ)) / 2 = z := by
    apply Complex.ext <;> simp
  have hneg : (((2 * z.re : ℝ) : ℂ) + Complex.I * ((-2 * z.im : ℝ) : ℂ)) / 2 = conj z := by
    (apply Complex.ext <;> simp); ring
  change fourierCoeff pair m = _ at hpair
  rw [hpos, hneg] at hpair
  rw [hpair]
  dsimp [z]
  ring

theorem fourierCoeff_circleHighPart {f : AddCircle T → ℝ} (hf : Continuous f) (m : ℤ) :
    fourierCoeff (fun θ => (circleHighPart T f θ : ℂ)) m =
      if m = 0 ∨ m = 1 ∨ m = -1 then 0 else fourierCoeff (fun θ => (f θ : ℂ)) m := by
  have hfc := Complex.continuous_ofReal.comp hf
  have hlc := Complex.continuous_ofReal.comp (continuous_circleLowPart T f)
  have hi := hfc.integrable_of_hasCompactSupport (μ := AddCircle.haarAddCircle) (HasCompactSupport.of_compactSpace _)
  have hli := hlc.integrable_of_hasCompactSupport (μ := AddCircle.haarAddCircle) (HasCompactSupport.of_compactSpace _)
  have heq : fourierCoeff (fun θ => (circleHighPart T f θ : ℂ)) m =
      fourierCoeff (fun θ => (f θ : ℂ)) m - fourierCoeff (fun θ => (circleLowPart T f θ : ℂ)) m := by
    unfold fourierCoeff
    simp only [circleHighPart, Complex.ofReal_sub, smul_sub]
    exact integral_sub (hi.fourier_smul (-m)) (hli.fourier_smul (-m))
  rw [heq, fourierCoeff_circleLowPart]
  by_cases h0 : m = 0
  · subst m
    rw [fourierCoeff_real_zero]
    simp
  by_cases h1 : m = 1
  · subst m
    simp
  by_cases hn : m = -1
  · subst m
    have hconj := circle_fourierCoeff_real_neg T f 1
    simp [hconj]
  · simp [h0, h1, hn]


end Steklov.Realization.Analytic.Holder
