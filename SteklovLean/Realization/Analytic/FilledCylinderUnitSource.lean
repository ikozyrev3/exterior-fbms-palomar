module

public import SteklovLean.Realization.Analytic.FilledCylinderUnitPatch
public import SteklovLean.Realization.Analytic.Holder.NonexpandingSourcePullback

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic.Neck
end Steklov.Realization.Analytic.Neck

@[expose] public section

/-! Global Holder regularity and norm control from actual unit chart data.
The right-hand side is an ordinary function; no global Source is assumed. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_b78453fd_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

section
variable {a A : ℝ} {α : ℝ≥0} (f : FilledCylinder a → ℝ)
    (hv : ∀ (t : Ici a) (θ : ℝ) (x : FilledUnitPatch t.val),
      |f (filledUnitPatchMap t θ x)|≤A)
    (hh : ∀ (t : Ici a) (θ : ℝ) (x y : FilledUnitPatch t.val),
      |f (filledUnitPatchMap t θ x)-f (filledUnitPatchMap t θ y)|≤A*dist x y^(α : ℝ))

include hv

theorem filledUnit_value_bound (p : FilledCylinder a) : |f p|≤A := by
  obtain ⟨t,θ,x,hx⟩ := filledUnitPatches_cover p
  rw [← hx]
  exact hv t θ x

include hh

theorem filledUnit_global_holder_bound (hA : 0≤A) (p q : FilledCylinder a) :
    |f p-f q|≤(2*A)*dist p q^(α : ℝ) := by
  by_cases hd : dist p q≤1
  · obtain ⟨t,θ,x,y,hx,hy⟩ := filledUnitPatches_cover_near_pair p q hd
    have h := hh t θ x y
    have hdist := filledUnitPatchMap_dist t θ x y
    rw [hx,hy] at hdist
    rw [hx,hy,← hdist] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith : A≤2*A) (by positivity))
  · have hp : 1≤dist p q^(α : ℝ) := by
      simpa only [Real.rpow_zero] using!
        Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge hd)) α.coe_nonneg
    have hb : |f p-f q|≤2*A :=
      (abs_sub _ _).trans (by linarith [filledUnit_value_bound f hv p,filledUnit_value_bound f hv q])
    exact hb.trans (le_mul_of_one_le_right (by positivity : 0≤2*A) hp)


end

def filledUnitPatchContinuous {a : ℝ} (t : Ici a) (θ : ℝ) :
    C(FilledUnitPatch t.val,FilledCylinder a) :=
  ⟨filledUnitPatchMap t θ,(isometry_filledUnitPatchMap t θ).continuous⟩

def filledUnitPatchSource {a : ℝ} {α : ℝ≥0} (t : Ici a) (θ : ℝ)
    (q : FilledCylinderSource a α) : Source (FilledUnitPatch t.val) α :=
  nonexpandingSourcePullback (filledUnitPatchContinuous t θ) (isometry_filledUnitPatchMap t θ).lipschitzWith q


end Steklov.Realization.Analytic
