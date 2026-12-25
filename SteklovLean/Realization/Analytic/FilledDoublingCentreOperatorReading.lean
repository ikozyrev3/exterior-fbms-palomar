module

public import SteklovLean.Realization.Analytic.FilledDoublingCentreNativeOperator
public import SteklovLean.Realization.Analytic.HoleDyadicPoissonCoordinates

@[expose] public section

/-! Inverse physical centre coordinates and exact native operator readings
with the genuine bounded coefficient Sources. -/
noncomputable section
open scoped NNReal ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_1be836c9_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def filledDoublingCentreCover (k : ℝ) (base z : ℝ × ℝ) : ℝ × ℝ :=
  (base.1+z.1/k,base.2+z.2/k)

theorem filledDoublingCentreCoordinates_cover {k : ℝ} (hk : 0<k) (base z : ℝ × ℝ) :
    filledDoublingCentreCoordinates k base (filledDoublingCentreCover k base z)=z := by
  apply Prod.ext <;> dsimp [filledDoublingCentreCoordinates,filledDoublingCentreCover] <;> field_simp [hk.ne'] <;> ring


def holeDyadicPhysicalCoordinates (s : ℝ) (p : HoleDyadicCylinder) : ℝ × ℝ :=
  (s*p.1.val*circleCosine (2*Real.pi) 1 p.2,s*p.1.val*circleSine (2*Real.pi) 1 p.2)


end Steklov.Realization.Analytic
