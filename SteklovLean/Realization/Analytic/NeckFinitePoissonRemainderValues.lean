module

public import SteklovLean.Realization.Analytic.NeckFinitePoissonRemainderOperator

@[expose] public section

/-! # Exact actual series values of the compatible weighted-exponential remainder -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_ed89feba_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem hasSum_finiteDiagonalPoissonRemainder_values {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (sine : Bool) (f : CircleC2Jet α) (p : AngularCylinder S) :
    HasSum (fun k : ℕ => ((modeFiniteDiagonalWeight ((k+2 : ℕ) : ℝ) S-1)*circleC2RealCoefficient f sine (k+2))*
      (Real.exp (((k+2 : ℕ) : ℝ)*(p.1.val-S))*realAngularMode (2 * Real.pi) sine ((k+2 : ℕ) : ℤ) p.2))
      (values (finiteDiagonalPoissonRemainderCLM hS hα0 hα1 sine f).val.1 p) :=
  hasSum_weightedRightPoisson_values hS hα0 hα1 _ _ _ f sine p

theorem hasSum_finiteCrossPoissonRemainder_values {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (sine : Bool) (f : CircleC2Jet α) (p : AngularCylinder S) :
    HasSum (fun k : ℕ => (modeFiniteCrossWeight ((k+2 : ℕ) : ℝ) S*circleC2RealCoefficient f sine (k+2))*
      (Real.exp (((k+2 : ℕ) : ℝ)*(p.1.val-S))*realAngularMode (2 * Real.pi) sine ((k+2 : ℕ) : ℤ) p.2))
      (values (finiteCrossPoissonRemainderCLM hS hα0 hα1 sine f).val.1 p) :=
  hasSum_weightedRightPoisson_values hS hα0 hα1 _ _ _ f sine p

/-- Both actual weights, both original end data and both genuine exponential
tails are retained in the value of the assembled compatible remainder. -/
theorem hasSum_finitePoissonRemainder_values {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (sine : Bool)
    (f g : CircleC2Jet α) (p : AngularCylinder S) :
    HasSum (fun k : ℕ =>
      (((modeFiniteDiagonalWeight ((k+2 : ℕ) : ℝ) S-1)*circleC2RealCoefficient g sine (k+2)-
        modeFiniteCrossWeight ((k+2 : ℕ) : ℝ) S*circleC2RealCoefficient f sine (k+2))*
          Real.exp (((k+2 : ℕ) : ℝ)*(p.1.val-S)) +
       ((modeFiniteDiagonalWeight ((k+2 : ℕ) : ℝ) S-1)*circleC2RealCoefficient f sine (k+2)-
        modeFiniteCrossWeight ((k+2 : ℕ) : ℝ) S*circleC2RealCoefficient g sine (k+2))*
          Real.exp (-((k+2 : ℕ) : ℝ)*(p.1.val+S)))*
        realAngularMode (2 * Real.pi) sine ((k+2 : ℕ) : ℤ) p.2)
      (values (finitePoissonRemainderCLM hS hα0 hα1 sine (f,g)).val.1 p) := by
  have hR := (hasSum_finiteDiagonalPoissonRemainder_values hS hα0 hα1 sine g p).sub
    (hasSum_finiteCrossPoissonRemainder_values hS hα0 hα1 sine f p)
  have hL := (hasSum_finiteDiagonalPoissonRemainder_values hS hα0 hα1 sine f (neckReflectionPoint S p)).sub
    (hasSum_finiteCrossPoissonRemainder_values hS hα0 hα1 sine g (neckReflectionPoint S p))
  have hs := hR.add hL
  change HasSum _ ((values (finiteDiagonalPoissonRemainderCLM hS hα0 hα1 sine g).val.1 p-
    values (finiteCrossPoissonRemainderCLM hS hα0 hα1 sine f).val.1 p)+
    (values (finiteDiagonalPoissonRemainderCLM hS hα0 hα1 sine f).val.1 (neckReflectionPoint S p)-
    values (finiteCrossPoissonRemainderCLM hS hα0 hα1 sine g).val.1 (neckReflectionPoint S p)))
  apply hs.congr_fun
  intro k
  dsimp only [neckReflectionPoint]
  have he : -((k+2 : ℕ) : ℝ)*(p.1.val+S) = ((k+2 : ℕ) : ℝ)*(-p.1.val-S) := by ring
  rw [he]
  ring

end Steklov.Realization.Analytic.Neck
