module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.CatenoidHarmonicEndData

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic.Holder
end Steklov.Realization.Analytic.Holder
namespace SteklovLean.CatenoidIntrinsicGradHess
end SteklovLean.CatenoidIntrinsicGradHess

@[expose] public section

/-! Exact metric contractions at scale a*cosh(sigma), and uniformly bounded
Holder covariant coordinates of actual compatible scalar cylinder jets.
These are tensor component estimates; comparison of local physical chart
Holder seminorms and the complete patch norm remains a separate obligation. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
open SteklovLean.CatenoidIntrinsicGradHess
open SteklovLean.CatenoidHarmonicEndData (catConformalFactor)

/-- Induced conformal metric coefficient after ambient homothety by a. -/
def scaledCatenoidMetricCoefficient (a σ : ℝ) : ℝ := a^2*catConformalFactor σ

def scaledCatenoidImmersion (a σ θ : ℝ) : ℝ × ℝ × ℝ :=
  a • SteklovLean.CatenoidHarmonicEndData.catImmersion σ θ

theorem hasDerivAt_scaledCatenoidImmersion_radial (a σ θ : ℝ) :
    HasDerivAt (fun t => scaledCatenoidImmersion a t θ)
      (a • SteklovLean.CatenoidHarmonicEndData.catTangentσ σ θ) σ :=
  HasDerivAt.const_smul a (SteklovLean.CatenoidHarmonicEndData.hasDerivAt_catImmersion_σ σ θ)

theorem hasDerivAt_scaledCatenoidImmersion_angular (a σ θ : ℝ) :
    HasDerivAt (fun t => scaledCatenoidImmersion a σ t)
      (a • SteklovLean.CatenoidHarmonicEndData.catTangentθ σ θ) θ :=
  HasDerivAt.const_smul a (SteklovLean.CatenoidHarmonicEndData.hasDerivAt_catImmersion_θ σ θ)

theorem dot3_smul_both (a : ℝ) (u v : ℝ × ℝ × ℝ) :
    SteklovLean.CatenoidHarmonicEndData.dot3 (a • u) (a • v) =
      a^2*SteklovLean.CatenoidHarmonicEndData.dot3 u v := by
  simp only [SteklovLean.CatenoidHarmonicEndData.dot3,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem scaledCatenoid_first_fundamental_form (a σ θ : ℝ) :
    let Ts := a • SteklovLean.CatenoidHarmonicEndData.catTangentσ σ θ
    let Tt := a • SteklovLean.CatenoidHarmonicEndData.catTangentθ σ θ
    SteklovLean.CatenoidHarmonicEndData.dot3 Ts Ts = scaledCatenoidMetricCoefficient a σ ∧
    SteklovLean.CatenoidHarmonicEndData.dot3 Tt Tt = scaledCatenoidMetricCoefficient a σ ∧
    SteklovLean.CatenoidHarmonicEndData.dot3 Ts Tt = 0 := by
  dsimp only
  simp only [dot3_smul_both,SteklovLean.CatenoidHarmonicEndData.catFFF_EE,
    SteklovLean.CatenoidHarmonicEndData.catFFF_GG,SteklovLean.CatenoidHarmonicEndData.catFFF_FF,
    scaledCatenoidMetricCoefficient,mul_zero,and_self]


theorem scaledCatenoidMetricCoefficient_eq (a σ : ℝ) :
    scaledCatenoidMetricCoefficient a σ = (a*Real.cosh σ)^2 := by
  unfold scaledCatenoidMetricCoefficient catConformalFactor
  ring

theorem scaledCatenoidMetricCoefficient_pos {a : ℝ} (ha : 0<a) (σ : ℝ) :
    0 < scaledCatenoidMetricCoefficient a σ := by
  rw [scaledCatenoidMetricCoefficient_eq]
  positivity


end Steklov.Realization.Analytic.Neck
