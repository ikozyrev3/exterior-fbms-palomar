module

public import SteklovLean.Realization.Analytic.NeckPoissonRestriction

@[expose] public section

/-! Actual isometric coordinates from the closed finite cylinder to the two half-cylinders. -/
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_307700c9_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def neckRightPoissonMap (S : ℝ) : C(AngularCylinder S,Ici (0 : ℝ) × AddCircle (2*Real.pi)) :=
  ⟨fun p => (⟨S-p.1.val,sub_nonneg.mpr p.1.property.2⟩,p.2),by fun_prop⟩

theorem neckLeftPoissonMap_isometry (S : ℝ) : Isometry (neckLeftPoissonMap S) :=
  neckLeftPoissonPoint_isometry S

theorem neckRightPoissonMap_isometry (S : ℝ) : Isometry (neckRightPoissonMap S) := by
  apply Isometry.of_dist_eq
  intro p z
  change max |(S-p.1.val)-(S-z.1.val)| (dist p.2 z.2) = max |p.1.val-z.1.val| (dist p.2 z.2)
  rw [show (S-p.1.val)-(S-z.1.val) = -(p.1.val-z.1.val) by ring,abs_neg]


end Steklov.Realization.Analytic.Neck
