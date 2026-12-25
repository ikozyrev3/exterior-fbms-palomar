module

public import SteklovLean.Realization.Analytic.NeckFiniteCorrectionValues
public import SteklovLean.Realization.Analytic.NeckFiniteHigherAssembly
public import SteklovLean.Realization.Analytic.NeckFinitePoissonRemainderValues

@[expose] public section

/-! # Exact identification with the original finite Jacobi higher reconstruction -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_242cb57f_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem finiteHigherPoissonAssemblyCLM_value {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (f g : CircleC2Jet α)
    (hf : ∀ (sine : Bool) (n : Fin 2), angularMoment (2 * Real.pi) f.val.1 sine (n.val : ℤ) = 0)
    (hg : ∀ (sine : Bool) (n : Fin 2), angularMoment (2 * Real.pi) g.val.1 sine (n.val : ℤ) = 0)
    (p : AngularCylinder S) :
    values (finiteHigherPoissonAssemblyCLM hS hα0 hα1 (f,g)).val.1 p =
      homogeneousHigherSumAll S f g p := by
  have hSpos : 0 < S := lt_of_lt_of_le zero_lt_one hS
  have hP := hasSum_principalFinitePoisson_values (zero_le_one.trans hS) hα0 hα1 f g hf hg p
  have hR := (hasSum_finitePoissonRemainder_values hS hα0 hα1 false f g p).add
    (hasSum_finitePoissonRemainder_values hS hα0 hα1 true f g p)
  have hC := (hasSum_finitePoissonCorrection_values hS hα1.le false f g p).add
    (hasSum_finitePoissonCorrection_values hS hα1.le true f g p)
  have hs := (hP.add hR).add hC
  have hold := (ContinuousMap.evalCLM ℝ p).hasSum
    ((hasSum_homogeneousHigherTerm hSpos hα1.le f g false).add
      (hasSum_homogeneousHigherTerm hSpos hα1.le f g true))
  change HasSum (fun k => homogeneousHigherTerm f g false k p + homogeneousHigherTerm f g true k p)
    (homogeneousHigherSumAll S f g p) at hold
  apply hs.unique
  apply hold.congr_fun
  intro k
  have hv (sine : Bool) : homogeneousHigherTerm f g sine k p =
      modeDirichlet ((k+2 : ℕ) : ℝ) S (circleC2RealCoefficient f sine (k+2))
        (circleC2RealCoefficient g sine (k+2)) p.1.val *
        realAngularMode (2 * Real.pi) sine ((k+2 : ℕ) : ℤ) p.2 := rfl
  simp only [principalFinitePoissonTerm,hv]
  rw [modeDirichlet_weighted_poisson_correction (by exact_mod_cast (show 2 ≤ k+2 by omega)) hSpos,
    modeDirichlet_weighted_poisson_correction (by exact_mod_cast (show 2 ≤ k+2 by omega)) hSpos]
  ring

end Steklov.Realization.Analytic.Neck
