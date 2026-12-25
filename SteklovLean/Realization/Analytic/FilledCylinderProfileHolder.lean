module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Topology.MetricSpace.Snowflaking
public import SteklovLean.Realization.Analytic.FilledCylinderSource
public import SteklovLean.Realization.Analytic.Holder.BoundedLipschitzLift

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic.Neck
end Steklov.Realization.Analytic.Neck

@[expose] public section

/-! Genuine bounded C1 profiles on a closed half-cylinder give joint Holder sources. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_e12c0537_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem filledCylinderProfile_lipschitz {a L : ℝ} (F : ℝ → ℝ)
    (hF : ∀ t, HasDerivAt F (deriv F t) t) (hL0 : 0≤L)
    (hL : ∀ t, a≤t → |deriv F t|≤L) (p q : FilledCylinder a) :
    |F p.1.val-F q.1.val|≤L*dist p q := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t (_ : t∈Ici a) => (hF t).hasDerivWithinAt)
    (fun t ht => (show ‖deriv F t‖≤L by simpa only [Real.norm_eq_abs] using hL t ht))
    (convex_Ici a) q.1.property p.1.property
  exact (show |F p.1.val-F q.1.val|≤L*|p.1.val-q.1.val| by
    simpa only [Real.norm_eq_abs] using h).trans
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hL0)

def filledCylinderProfileSource {a M L : ℝ} {α : ℝ≥0} (hα1 : (α : ℝ)≤1)
    (F : ℝ → ℝ) (hF : ∀ t, HasDerivAt F (deriv F t) t)
    (hM : ∀ t, a≤t → |F t|≤M) (hL0 : 0≤L) (hL : ∀ t, a≤t → |deriv F t|≤L) :
    Source (FilledCylinder a) α :=
  boundedLipschitzHolderSource hα1
    ⟨fun p => F p.1.val,
      (continuous_iff_continuousAt.mpr (fun t => (hF t).continuousAt)).comp
        (continuous_subtype_val.comp continuous_fst)⟩
    M L (fun p => hM p.1.val p.1.property) hL0 (filledCylinderProfile_lipschitz F hF hL0 hL)

theorem norm_filledCylinderProfileSource_le {a M L : ℝ} {α : ℝ≥0} (hα1 : (α : ℝ)≤1)
    (F : ℝ → ℝ) (hF : ∀ t, HasDerivAt F (deriv F t) t) (hM0 : 0≤M)
    (hM : ∀ t, a≤t → |F t|≤M) (hL0 : 0≤L) (hL : ∀ t, a≤t → |deriv F t|≤L) :
    ‖filledCylinderProfileSource hα1 F hF hM hL0 hL‖≤max (2*M) L :=
  norm_boundedLipschitzHolderSource_le hα1 _ M L hM0 _ hL0 _

end Steklov.Realization.Analytic
