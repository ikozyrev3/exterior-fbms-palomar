module

public import SteklovLean.Realization.Analytic.NeckFiniteCorrectionOperator
public import SteklovLean.Realization.Analytic.NeckFinitePoissonRemainderOperator
public import SteklovLean.Realization.Analytic.NeckPrincipalPoissonSeries

@[expose] public section

/-! # Complete compatible assembly of the finite higher-mode continuation
Equality with the original finite Jacobi reconstruction is proved separately.
-/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_dcd9b741_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def finiteHigherPoissonAssemblyCLM {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    (CircleC2Jet α × CircleC2Jet α) →L[ℝ] NeckC2HolderJet (zero_le_one.trans hS) α :=
  (principalFinitePoissonCLM (zero_le_one.trans hS) hα0 hα1 +
    (finitePoissonRemainderCLM hS hα0 hα1 false + finitePoissonRemainderCLM hS hα0 hα1 true)) +
    (finitePoissonCorrectionCLM hS hα1.le false + finitePoissonCorrectionCLM hS hα1.le true)

theorem norm_finiteHigherPoissonAssemblyCLM_le {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ‖finiteHigherPoissonAssemblyCLM hS hα0 hα1‖ ≤
      2*poissonC2HolderConstant α + 36*poissonExponentialRemainderBound α + 12*poissonCorrectionJetBound α := by
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_principalFinitePoissonCLM_le (zero_le_one.trans hS) hα0 hα1)
      ((norm_add_le _ _).trans (add_le_add
        (norm_finitePoissonRemainderCLM_le hS hα0 hα1 false)
        (norm_finitePoissonRemainderCLM_le hS hα0 hα1 true)))))
    ((norm_add_le _ _).trans (add_le_add
      (norm_finitePoissonCorrectionCLM_le hS hα1.le false)
      (norm_finitePoissonCorrectionCLM_le hS hα1.le true)))).trans_eq
  ring

def principalFinitePoissonTerm {S : ℝ} {α : ℝ≥0} (f g : CircleC2Jet α)
    (sine : Bool) (k : ℕ) (p : AngularCylinder S) : ℝ :=
  (circleC2RealCoefficient f sine (k+2)*Real.exp (-((k+2 : ℕ) : ℝ)*(p.1.val+S)) +
    circleC2RealCoefficient g sine (k+2)*Real.exp (((k+2 : ℕ) : ℝ)*(p.1.val-S)))*
    realAngularMode (2 * Real.pi) sine ((k+2 : ℕ) : ℤ) p.2

theorem hasSum_principalFinitePoisson_values {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (f g : CircleC2Jet α)
    (hf : ∀ (sine : Bool) (n : Fin 2), angularMoment (2 * Real.pi) f.val.1 sine (n.val : ℤ) = 0)
    (hg : ∀ (sine : Bool) (n : Fin 2), angularMoment (2 * Real.pi) g.val.1 sine (n.val : ℤ) = 0)
    (p : AngularCylinder S) :
    HasSum (fun k => principalFinitePoissonTerm f g false k p + principalFinitePoissonTerm f g true k p)
      (values (principalFinitePoissonCLM hS hα0 hα1 (f,g)).val.1 p) := by
  rw [principalFinitePoissonCLM_value]
  have hs := (hasSum_halfCylinderPoisson_high hα1.le f hf (neckLeftPoissonPoint S p)).add
    (hasSum_halfCylinderPoisson_high hα1.le g hg (neckLeftPoissonPoint S (neckReflectionPoint S p)))
  apply hs.congr_fun
  intro k
  dsimp only [principalFinitePoissonTerm,neckLeftPoissonPoint,neckReflectionPoint]
  have hL : -((k+2 : ℕ) : ℝ)*(p.1.val+S) = -((k+2 : ℕ) : ℝ)*(S+p.1.val) := by ring
  have hR : ((k+2 : ℕ) : ℝ)*(p.1.val-S) = -((k+2 : ℕ) : ℝ)*(S+-p.1.val) := by ring
  rw [hL,hR]
  ring

end Steklov.Realization.Analytic.Neck
