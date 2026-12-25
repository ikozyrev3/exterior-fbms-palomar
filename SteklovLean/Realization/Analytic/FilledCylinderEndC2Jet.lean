module

public import SteklovLean.Realization.Analytic.FilledCylinderRadialC2Jet
public import SteklovLean.Realization.Analytic.FilledCylinderUnweightC2Jet

@[expose] public section

/-! An actual constant plus exponentially decaying C2 Holder remainder,
as a genuine unweighted compatible jet on the same closed cylinder. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic
open Holder Set

def filledCylinderConstantSource (a : ℝ) (α : ℝ≥0) (C : ℝ) : FilledCylinderSource a α :=
  ofBounded (BoundedContinuousFunction.const (FilledCylinder a) C) 0 (by
    intro p q
    simp)

def filledCylinderConstantC2Jet (a : ℝ) (α : ℝ≥0) (C : ℝ) : FilledC2HolderJet a α :=
  filledCylinderRadialC2Jet (filledCylinderConstantSource a α C) 0 0
    (fun _ => C) (fun _ => 0) (fun _ => 0) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun t _ => (hasDerivAt_const t C).hasDerivWithinAt)
    (fun t _ => (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt)

section
variable {a δ : ℝ} {α : ℝ≥0} (hα1 : (α : ℝ)≤1)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1)

def filledCylinderEndC2Jet (C : ℝ) (U : FilledC2HolderJet a α) : FilledC2HolderJet a α :=
  filledCylinderConstantC2Jet a α C+filledCylinderUnweightC2Jet hα1 ha hδ hδ1 U

theorem filledCylinderEndC2Jet_value (C : ℝ) (U : FilledC2HolderJet a α) (p : FilledCylinder a) :
    values ((filledCylinderEndC2Jet hα1 ha hδ hδ1 C U).val 0) p=
      C+Real.exp (-δ*p.1.val)*values (U.val 0) p := rfl

theorem filledCylinderEndC2Jet_radial (C : ℝ) (U : FilledC2HolderJet a α) (p : FilledCylinder a) :
    values ((filledCylinderEndC2Jet hα1 ha hδ hδ1 C U).val 1) p=
      Real.exp (-δ*p.1.val)*(values (U.val 1) p-δ*values (U.val 0) p) := by
  change (0 : ℝ)+Real.exp (-δ*p.1.val)*(values (U.val 1) p-δ*values (U.val 0) p)=_
  exact zero_add _

theorem filledCylinderEndC2Jet_radial_second (C : ℝ) (U : FilledC2HolderJet a α) (p : FilledCylinder a) :
    values ((filledCylinderEndC2Jet hα1 ha hδ hδ1 C U).val 3) p=
      Real.exp (-δ*p.1.val)*(values (U.val 3) p-2*δ*values (U.val 1) p+δ^2*values (U.val 0) p) := by
  change (0 : ℝ)+Real.exp (-δ*p.1.val)*(values (U.val 3) p-(2*δ)*values (U.val 1) p+δ^2*values (U.val 0) p)=_
  exact zero_add _

theorem filledCylinderEndC2Jet_angular_second (C : ℝ) (U : FilledC2HolderJet a α) (p : FilledCylinder a) :
    values ((filledCylinderEndC2Jet hα1 ha hδ hδ1 C U).val 5) p=
      Real.exp (-δ*p.1.val)*values (U.val 5) p := by
  change (0 : ℝ)+Real.exp (-δ*p.1.val)*values (U.val 5) p=_
  exact zero_add _
end
end Steklov.Realization.Analytic
