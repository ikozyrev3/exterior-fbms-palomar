module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Analytic.NeckScaledCatenoidDerivatives

@[expose] public section

/-! Smooth physical catenoid parametrizations, their actual coordinate
partial derivatives and uniformly nondegenerate induced metric on the
physical scale patches. Dot products here are the literal Euclidean dot3. -/
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open SteklovLean.CatenoidHarmonicEndData (dot3 catTangentσ catTangentθ)

def physicalCatenoidChart (a r θ₀ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  scaledCatenoidImmersion a (p.1/r) (θ₀+p.2/r)


def physicalCatenoidRadialTangent (a r θ₀ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1/r) • (a • catTangentσ (p.1/r) (θ₀+p.2/r))

def physicalCatenoidAngularTangent (a r θ₀ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1/r) • (a • catTangentθ (p.1/r) (θ₀+p.2/r))

theorem hasDerivAt_physicalCatenoidChart_radial (a r θ₀ : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun x => physicalCatenoidChart a r θ₀ (x,p.2))
      (physicalCatenoidRadialTangent a r θ₀ p) p.1 := by
  have h := (hasDerivAt_scaledCatenoidImmersion_radial a (p.1/r) (θ₀+p.2/r)).scomp p.1 ((hasDerivAt_id p.1).div_const r)
  simpa only [Function.comp_def] using! h

theorem hasDerivAt_physicalCatenoidChart_angular (a r θ₀ : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun y => physicalCatenoidChart a r θ₀ (p.1,y))
      (physicalCatenoidAngularTangent a r θ₀ p) p.2 := by
  have h := (hasDerivAt_scaledCatenoidImmersion_angular a (p.1/r) (θ₀+p.2/r)).scomp p.2
    ((hasDerivAt_const p.2 θ₀).add ((hasDerivAt_id p.2).div_const r))
  simpa only [zero_add] using! h

theorem physicalCatenoidChart_first_fundamental_form (a r θ₀ : ℝ) (p : ℝ × ℝ) :
    let Ts := physicalCatenoidRadialTangent a r θ₀ p
    let Tt := physicalCatenoidAngularTangent a r θ₀ p
    dot3 Ts Ts=scaledCatenoidMetricCoefficient a (p.1/r)/r^2 ∧
      dot3 Tt Tt=scaledCatenoidMetricCoefficient a (p.1/r)/r^2 ∧ dot3 Ts Tt=0 := by
  have h := scaledCatenoid_first_fundamental_form a (p.1/r) (θ₀+p.2/r)
  dsimp only at h
  dsimp only [physicalCatenoidRadialTangent,physicalCatenoidAngularTangent]
  constructor
  · rw [dot3_smul_both,h.1]
    simp only [div_eq_mul_inv]; ring
  · constructor
    · rw [dot3_smul_both,h.2.1]
      simp only [div_eq_mul_inv]; ring
    · rw [dot3_smul_both,h.2.2,mul_zero]

theorem dot3_linear_combination_sq (u v : ℝ × ℝ × ℝ) (x y : ℝ) :
    dot3 (x • u+y • v) (x • u+y • v)=x^2*dot3 u u+2*x*y*dot3 u v+y^2*dot3 v v := by
  simp only [dot3,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring


end Steklov.Realization.Analytic.Neck
