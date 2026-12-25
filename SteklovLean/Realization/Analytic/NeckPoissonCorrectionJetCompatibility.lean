module

public import SteklovLean.Realization.Analytic.NeckC2HolderJet
public import SteklovLean.Realization.Analytic.NeckPoissonCorrectionJetDerivatives

@[expose] public section

/-! # Genuine correction modes satisfy the closed coordinate compatibility equations -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_56ede3d1_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem rightPoissonCorrectionJetMode_mem {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) {n : ℕ} (hn : 2 ≤ n) (sine : Bool) :
    rightPoissonCorrectionJetMode hα1 S hn sine ∈ neckC2JetSubmodule hS α := by
  let U := rightPoissonCorrectionJetMode hα1 S hn sine
  have hv := rightPoissonCorrectionJetMode_values hα1 S hn sine
  apply (mem_neckC2JetSubmodule_iff hS U).mpr
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply neckRadialCompatible_of_global hS U.1 U.2.1
    intro φ
    let m := realAngularMode (2 * Real.pi) sine (n : ℤ) φ
    refine ⟨⟨fun x => modeRightPoissonCorrection (n : ℝ) S x*m, ?_⟩,
      ⟨fun x => modeRightPoissonCorrectionFirst (n : ℝ) S x*m, ?_⟩, ?_, ?_, ?_⟩
    · exact continuous_iff_continuousAt.mpr (fun x => ((hasDerivAt_modeRightPoissonCorrection (n : ℝ) S x).mul_const m).continuousAt)
    · exact continuous_iff_continuousAt.mpr (fun x => ((hasDerivAt_modeRightPoissonCorrectionFirst (n : ℝ) S x).mul_const m).continuousAt)
    · intro x; exact (hv (x,φ)).1
    · intro x; exact (hv (x,φ)).2.1
    · intro x; exact (hasDerivAt_modeRightPoissonCorrection (n : ℝ) S x).mul_const m
  · apply neckRadialCompatible_of_global hS U.2.1 U.2.2.2.1
    intro φ
    let m := realAngularMode (2 * Real.pi) sine (n : ℤ) φ
    refine ⟨⟨fun x => modeRightPoissonCorrectionFirst (n : ℝ) S x*m, ?_⟩,
      ⟨fun x => modeRightPoissonCorrectionSecond (n : ℝ) S x*m, ?_⟩, ?_, ?_, ?_⟩
    · exact continuous_iff_continuousAt.mpr (fun x => ((hasDerivAt_modeRightPoissonCorrectionFirst (n : ℝ) S x).mul_const m).continuousAt)
    · exact continuous_iff_continuousAt.mpr (fun x => ((hasDerivAt_modeRightPoissonCorrectionSecond (n : ℝ) S x).mul_const m).continuousAt)
    · intro x; exact (hv (x,φ)).2.1
    · intro x; exact (hv (x,φ)).2.2.2.1
    · intro x; exact (hasDerivAt_modeRightPoissonCorrectionFirst (n : ℝ) S x).mul_const m
  · apply neckRadialCompatible_of_global hS U.2.2.1 U.2.2.2.2.1
    intro φ
    let m := realAngularMode (2 * Real.pi) (!sine) (n : ℤ) φ
    let c := correctionAngularSign sine*(n : ℝ)
    refine ⟨⟨fun x => c*modeRightPoissonCorrection (n : ℝ) S x*m, ?_⟩,
      ⟨fun x => c*modeRightPoissonCorrectionFirst (n : ℝ) S x*m, ?_⟩, ?_, ?_, ?_⟩
    · exact continuous_iff_continuousAt.mpr (fun x => (((hasDerivAt_modeRightPoissonCorrection (n : ℝ) S x).const_mul c).mul_const m).continuousAt)
    · exact continuous_iff_continuousAt.mpr (fun x => (((hasDerivAt_modeRightPoissonCorrectionFirst (n : ℝ) S x).const_mul c).mul_const m).continuousAt)
    · intro x; exact (hv (x,φ)).2.2.1
    · intro x; exact (hv (x,φ)).2.2.2.2.1
    · intro x; exact ((hasDerivAt_modeRightPoissonCorrection (n : ℝ) S x).const_mul c).mul_const m
  · apply neckAngularCompatible_of_hasDerivAt S U.1 U.2.2.1
    intro t θ
    have he : (fun x : ℝ => values U.1 (t,(x : AddCircle (2 * Real.pi)))) =
        (fun x : ℝ => rightCorrectionLiftedMode S n sine t.val x) := by
      funext x
      exact (hv (t,(x : AddCircle (2 * Real.pi)))).1
    rw [he, (hv (t,(θ : AddCircle (2 * Real.pi)))).2.2.1]
    exact hasDerivAt_rightCorrectionLiftedMode_angular S n sine t.val θ
  · apply neckAngularCompatible_of_hasDerivAt S U.2.1 U.2.2.2.2.1
    intro t θ
    have he : (fun x : ℝ => values U.2.1 (t,(x : AddCircle (2 * Real.pi)))) =
        (fun x : ℝ => deriv (fun y : ℝ => rightCorrectionLiftedMode S n sine y x) t.val) := by
      funext x
      exact (hv (t,(x : AddCircle (2 * Real.pi)))).2.1 |>.trans
        (hasDerivAt_rightCorrectionLiftedMode_radial S n sine t.val x).deriv.symm
    rw [he, (hv (t,(θ : AddCircle (2 * Real.pi)))).2.2.2.2.1]
    exact hasDerivAt_rightCorrectionLiftedMode_mixed_angular S n sine t.val θ
  · apply neckAngularCompatible_of_hasDerivAt S U.2.2.1 U.2.2.2.2.2
    intro t θ
    have he : (fun x : ℝ => values U.2.2.1 (t,(x : AddCircle (2 * Real.pi)))) =
        (fun x : ℝ => deriv (fun y : ℝ => rightCorrectionLiftedMode S n sine t.val y) x) := by
      funext x
      exact (hv (t,(x : AddCircle (2 * Real.pi)))).2.2.1 |>.trans
        (hasDerivAt_rightCorrectionLiftedMode_angular S n sine t.val x).deriv.symm
    rw [he, (hv (t,(θ : AddCircle (2 * Real.pi)))).2.2.2.2.2]
    exact hasDerivAt_rightCorrectionLiftedMode_second_angular S n sine t.val θ


end Steklov.Realization.Analytic.Neck
