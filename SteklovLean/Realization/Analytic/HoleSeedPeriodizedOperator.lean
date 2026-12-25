module

public import SteklovLean.Realization.Analytic.FilledCutoffLocalization
public import SteklovLean.Realization.Analytic.HoleResidualConformalNormalization
public import SteklovLean.Realization.Analytic.NativeGlobalJacobiPeriodization

@[expose] public section

/-! Periodization of the genuine cutoff Poisson seed: all local regularity
is derived outside the translated holes, not added as a C2 premise. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck

def holeCartesianFixedCutoffComplexValue (R : ℝ) {α : ℝ≥0}
    (f : CircleC2Jet α) (z : ℂ) : ℝ :=
  holeCartesianFixedCutoffValue R f.val.1 (Complex.equivRealProdCLM z)

theorem holeCartesianFixedCutoffComplexValue_zero {R : ℝ} {α : ℝ≥0}
    (f : CircleC2Jet α) (z : ℂ) (hz : 3≤‖z‖) :
    holeCartesianFixedCutoffComplexValue R f z=0 := by
  have he : realPolarPoint ‖z‖ z.arg=Complex.equivRealProdCLM z := by
    apply Prod.ext
    · exact Complex.norm_mul_cos_arg z
    · exact Complex.norm_mul_sin_arg z
  unfold holeCartesianFixedCutoffComplexValue
  rw [← he,holeCartesianFixedCutoffValue_polar R f.val.1 (by linarith)]
  unfold holeFixedCutoffValue
  rw [filledRadialCutoffDerivative_zero_outside (by rw [abs_of_nonneg (norm_nonneg z)]; linarith : 2 < |‖z‖|) 0,zero_mul]

theorem holeCartesianFixedCutoff_periodized_native {d L R : ℝ}
    (hd0 : FilledRange d) (hd : d≤1/2) (hL : 0<L) (hR : 0<R) {α : ℝ≥0}
    (f : CircleC2Jet α) (φ : C(ℝ×ℝ,ℂ)) (hφ : ContDiff ℝ 2 φ) (p : ℝ×ℝ)
    (hout : ∀ n : ℤ, R<‖φ p+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I‖) :
    ContDiffAt ℝ 2 (fun q ↦ verticalPeriodization L (holeCartesianFixedCutoffComplexValue R f) (φ q)) p ∧
    Summable (fun n : ℤ ↦ filledDoublingNativeGlobalConjugatedJacobi hd0 hd
      (fun q ↦ holeCartesianFixedCutoffComplexValue R f (φ q+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)) p) ∧
    filledDoublingNativeGlobalConjugatedJacobi hd0 hd
      (fun q ↦ verticalPeriodization L (holeCartesianFixedCutoffComplexValue R f) (φ q)) p=
      ∑' n : ℤ, filledDoublingNativeGlobalConjugatedJacobi hd0 hd
        (fun q ↦ holeCartesianFixedCutoffComplexValue R f (φ q+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)) p := by
  apply filledDoublingNativeGlobalConjugatedJacobi_verticalPeriodization hd0 hd hL _
    (fun z hz ↦ holeCartesianFixedCutoffComplexValue_zero f z hz) φ p
  intro n
  have hreg := contDiffAt_holeCartesianFixedCutoffValue_complex hR f
    (φ p+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I) (hout n)
  exact hreg.comp p (Complex.equivRealProdCLM.contDiff.contDiffAt.comp p
    (hφ.contDiffAt.add contDiffAt_const))

end Steklov.Realization.Analytic
