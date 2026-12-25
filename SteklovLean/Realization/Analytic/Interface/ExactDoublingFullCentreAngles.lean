module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs

@[expose] public section

/-!
# Input interface: exact-doubling full-centre angles

The pinned exact finite-doubling theorem states that its full-centre angles
converge to the regular `γ`-gon (source lines 698--699 and 748--759).
This interface records only that angle convergence on the actual quotient
circle. It contains no separation, patch, or lifting conclusion.
-/

open Filter Topology

namespace Steklov.Realization.Analytic.Interface

local instance localInstance_0a718625_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The `i`th vertex of the regular `γ`-gon, as a point of the angle circle. -/
noncomputable def articleRegularPolygonAngle (γ : ℕ) (i : Fin γ) : AddCircle (2 * Real.pi) :=
  ((2 * Real.pi * (i.val : ℝ) / (γ : ℝ)) : ℝ)

/-- The vertices of a regular polygon are distinct whenever its number of
vertices is positive. -/
theorem articleRegularPolygonAngle_injective {γ : ℕ} (hγ : 0 < γ) :
    Function.Injective (articleRegularPolygonAngle γ) := by
  intro i j hij
  have hγr : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.mpr hγ
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  have hi : (2 * Real.pi * (i.val : ℝ) / (γ : ℝ)) ∈
      Set.Ico (0 : ℝ) (0 + 2 * Real.pi) := by
    constructor
    · positivity
    · rw [zero_add, div_lt_iff₀ hγr]
      have hlt := mul_lt_mul_of_pos_left (Nat.cast_lt.mpr i.isLt) hp
      nlinarith
  have hj : (2 * Real.pi * (j.val : ℝ) / (γ : ℝ)) ∈
      Set.Ico (0 : ℝ) (0 + 2 * Real.pi) := by
    constructor
    · positivity
    · rw [zero_add, div_lt_iff₀ hγr]
      have hlt := mul_lt_mul_of_pos_left (Nat.cast_lt.mpr j.isLt) hp
      nlinarith
  have hreal : 2 * Real.pi * (i.val : ℝ) / (γ : ℝ) =
      2 * Real.pi * (j.val : ℝ) / (γ : ℝ) :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico hi hj).mp hij
  have hmul : (2 * Real.pi) * (i.val : ℝ) = (2 * Real.pi) * (j.val : ℝ) := by
    have h := congrArg (fun x : ℝ => x * (γ : ℝ)) hreal
    field_simp [hγr.ne'] at h
    nlinarith
  have hval : i.val = j.val := by
    have hvalR : (i.val : ℝ) = (j.val : ℝ) := mul_left_cancel₀ hp.ne' hmul
    exact_mod_cast hvalR
  exact Fin.ext hval

/-- The exact full-centre angles from the zero-force finite-doubling data,
with their article regular-polygon limit. It is proved for the balanced data by `pathFullAngles` in `Analytic.DoublingInstance`. -/
structure ExactDoublingFullCentreAngles (γ : ℕ) where
  gamma_pos : 0 < γ
  angle : ℝ → Fin γ → AddCircle (2 * Real.pi)
  angle_tendsto : ∀ i,
    Tendsto (fun d : ℝ => angle d i) (𝓝[>] (0 : ℝ))
      (𝓝 (articleRegularPolygonAngle γ i))

end Steklov.Realization.Analytic.Interface
