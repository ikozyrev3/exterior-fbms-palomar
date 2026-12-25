module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.TransferInstance
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic
public import SteklovLean.Realization.Analytic.Holder.Source

@[expose] public section

/-! # Actual derivative compatibility of absolutely convergent Hölder pairs
The derivative is proved for the represented sum; it is not supplied as a
field or inferred solely from convergence in an ambient product.
-/
open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Holder

def sourceEvalCLM {X : Type*} [MetricSpace X] (α : ℝ≥0) (x : X) : Source X α →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => values f x
      map_add' := by intro f g; rfl
      map_smul' := by intro c f; rfl }
    1 (fun f => by simpa only [Real.norm_eq_abs, one_mul] using! abs_values_le_norm f x)

def circleHolderPairEvalCLM (α : ℝ≥0) (second : Bool) (x : AddCircle (2 * Real.pi)) :
    (Source (AddCircle (2 * Real.pi)) α × Source (AddCircle (2 * Real.pi)) α) →L[ℝ] ℝ :=
  (sourceEvalCLM α x).comp
    (if second then ContinuousLinearMap.snd ℝ _ _ else ContinuousLinearMap.fst ℝ _ _)

theorem circleHolderPair_second_eval_bound {α : ℝ≥0}
    (f : Source (AddCircle (2 * Real.pi)) α × Source (AddCircle (2 * Real.pi)) α)
    (x : AddCircle (2 * Real.pi)) : ‖values f.2 x‖ ≤ ‖f‖ := by
  have h : ‖values f.2 x‖ ≤ ‖f.2‖ := by simpa only [Real.norm_eq_abs] using abs_values_le_norm f.2 x
  exact h.trans (norm_snd_le f)

theorem hasDerivAt_tsum_circleHolderPair {α : ℝ≥0}
    (f : ℕ → Source (AddCircle (2 * Real.pi)) α × Source (AddCircle (2 * Real.pi)) α)
    (hsNorm : Summable (fun k => ‖f k‖))
    (hd : ∀ (k : ℕ) (t : ℝ), HasDerivAt (fun x : ℝ => values (f k).1 (x : AddCircle (2 * Real.pi)))
      (values (f k).2 (t : AddCircle (2 * Real.pi))) t) (t : ℝ) :
    HasDerivAt (fun x : ℝ => values (∑' k, f k).1 (x : AddCircle (2 * Real.pi)))
      (values (∑' k, f k).2 (t : AddCircle (2 * Real.pi))) t := by
  have hs : Summable f := Summable.of_norm hsNorm
  have h0 : Summable (fun k => values (f k).1 ((0 : ℝ) : AddCircle (2 * Real.pi))) :=
    (circleHolderPairEvalCLM α false 0).summable hs
  have h := hasDerivAt_tsum hsNorm hd
    (fun k x => circleHolderPair_second_eval_bound (f k) (x : AddCircle (2 * Real.pi))) h0 t
  have hv (x : AddCircle (2 * Real.pi)) :
      (∑' k, values (f k).1 x) = values (∑' k, f k).1 x :=
    ((circleHolderPairEvalCLM α false x).map_tsum hs).symm
  have hg (x : AddCircle (2 * Real.pi)) :
      (∑' k, values (f k).2 x) = values (∑' k, f k).2 x :=
    ((circleHolderPairEvalCLM α true x).map_tsum hs).symm
  simpa only [hv, hg] using h

end Steklov.Realization.Analytic.Holder
