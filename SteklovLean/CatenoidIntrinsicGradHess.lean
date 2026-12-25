module

public import SteklovLean.CatenoidHarmonicEndData

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

@[expose] public section

/-!
# The covariant Hessian of the catenoid in isothermal coordinates

The metric of the catenoid is `cosh²σ (dσ² + dθ²)`. The diagonal components of the covariant Hessian
carry the Christoffel correction `tanh σ = ∂_σ log cosh σ` (`hasDerivAt_logCosh`):
`H_σσ = F_σσ - tanh σ F_σ`, `H_θθ = F_θθ + tanh σ F_σ`. In the trace the corrections cancel
(`hessTrace_eq`).

The components are defined from the numbers `F_σ`, `F_σσ`, `F_θθ`; the module contains no statement on
weighted Sobolev norms.
-/

open Real

open SteklovLean.CatenoidHarmonicEndData (catConformalFactor catConformalFactor_pos
  catConformalFactor_ne_zero catImmersion_baseNormSq)

noncomputable section

namespace SteklovLean.CatenoidIntrinsicGradHess


/-- The Christoffel coefficient of the isothermal metric is `tanh σ = ∂_σ log cosh σ`, the
half-log-derivative of the derived conformal factor `λ = cosh²σ`. -/
theorem hasDerivAt_logCosh (σ : ℝ) :
    HasDerivAt (fun σ => Real.log (Real.cosh σ)) (Real.tanh σ) σ := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact (Real.hasDerivAt_cosh σ).log (Real.cosh_pos σ).ne'

/-- Covariant Hessian component `H_σσ = F_σσ − Γ^σ_σσ F_σ = F_σσ − tanh σ · F_σ`. -/
def hessσσOf (σ Fs Fss : ℝ) : ℝ := Fss - Real.tanh σ * Fs

/-- Covariant Hessian component `H_θθ = F_θθ − Γ^σ_θθ F_σ = F_θθ + tanh σ · F_σ`. -/
def hessθθOf (σ Fs Ftt : ℝ) : ℝ := Ftt + Real.tanh σ * Fs


/-- **The covariant Laplacian trace collapses to the flat one.**  The Christoffel `tanh σ`
corrections of `H_σσ` and `H_θθ` cancel: `H_σσ + H_θθ = F_σσ + F_θθ`.  Hence the `g`-Laplacian
`Δ_g F = cosh⁻²σ (F_σσ + F_θθ)` is `cosh⁻²σ` times the flat Laplacian — the conformal-invariance
identity of `catModeRadial`. -/
theorem hessTrace_eq (σ Fs Fss Ftt : ℝ) :
    hessσσOf σ Fs Fss + hessθθOf σ Fs Ftt = Fss + Ftt := by
  rw [hessσσOf, hessθθOf]; ring


end SteklovLean.CatenoidIntrinsicGradHess

end

section AxiomCheck

open SteklovLean.CatenoidIntrinsicGradHess


end AxiomCheck
