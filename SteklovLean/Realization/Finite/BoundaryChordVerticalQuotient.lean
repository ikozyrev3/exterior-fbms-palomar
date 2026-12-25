module

public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Finite.LogarithmicPoleSmoothCorrection

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
local instance chordVerticalQuotientHessianNorm : NormedAddCommGroup
    ((ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ)) := ContinuousLinearMap.toNormedAddCommGroup

/-- The real-axis normalized sinh correction has a zero first jet. -/
theorem realSinch_squared_correction_zero_jet :
    let f : ℝ × ℝ → ℝ := fun x => 1-‖poleSinch (x.1 : ℂ)‖^2
    ContDiffAt ℝ 3 f 0 ∧ f 0 = 0 ∧ fderiv ℝ f 0 = 0 := by
  dsimp only
  let L : ℝ × ℝ → ℂ := fun x => (x.1 : ℂ)
  let S : ℝ × ℝ → ℂ := fun x => poleSinch (L x)
  let H : ℂ → ℝ := fun z => 1-Complex.normSq z
  have hL : ContDiff ℝ ∞ L := Complex.ofRealCLM.contDiff.comp contDiff_fst
  have hL0 : L 0 = 0 := by simp [L]
  have hSinch : ContDiffAt ℝ 3 poleSinch 0 :=
    ((poleSinch_analyticAt_zero.contDiffAt (n := (3:ℕ∞ω))).restrict_scalars ℝ)
  have hS : ContDiffAt ℝ 3 S 0 := by
    apply (show ContDiffAt ℝ 3 poleSinch (L 0) by simpa [hL0] using hSinch).comp 0
    exact hL.contDiffAt.of_le (by simp)
  have hH : ContDiff ℝ ∞ H := by
    dsimp [H,Complex.normSq_apply]
    exact contDiff_const.sub ((Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff))
  have hF : ContDiffAt ℝ 3 (fun x : ℝ × ℝ => 1-‖poleSinch (x.1 : ℂ)‖^2) 0 := by
    simpa only [S,L,H,Function.comp_def,Complex.sq_norm] using (hH.contDiffAt.of_le (by simp)).comp 0 hS
  have h0 : (1:ℝ)-‖poleSinch ((0:ℝ × ℝ).1 : ℂ)‖^2 = 0 := by simp [poleSinch_zero]
  have hSder : fderiv ℝ S 0 = 0 := by
    have hsinch0 : HasFDerivAt poleSinch (0 : ℂ →L[ℝ] ℂ) 0 := by
      simpa using poleSinch_hasDerivAt_zero.hasFDerivAt.restrictScalars ℝ
    have hsinchL : HasFDerivAt poleSinch (0 : ℂ →L[ℝ] ℂ) (L 0) := by simpa [hL0] using hsinch0
    have hh := hsinchL.comp 0 (hL.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    change HasFDerivAt S _ 0 at hh
    simpa using hh.fderiv
  have hd : fderiv ℝ (fun x : ℝ × ℝ => 1-‖poleSinch (x.1 : ℂ)‖^2) 0 = 0 := by
    have hh := fderiv_comp (0:ℝ × ℝ) (hH.contDiffAt.differentiableAt (by simp)) (hS.differentiableAt (by norm_num))
    change fderiv ℝ (H ∘ S) 0 = _ at hh
    rw [hSder] at hh
    simpa only [H,S,L,Function.comp_def,Complex.sq_norm,ContinuousLinearMap.comp_zero] using hh
  exact ⟨hF,h0,hd⟩


end SteklovLean.Realization.Finite
