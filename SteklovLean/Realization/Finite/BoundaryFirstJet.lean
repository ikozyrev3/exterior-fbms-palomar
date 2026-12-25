module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Normed.Group.Tannery
public import SteklovLean.Realization.Finite.BoundaryTraceSmoothness

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- The tangential derivative of the actual boundary pole at every
separated real angular lift. -/
theorem boundaryCylinderPolePullback_boundary_differentiableAt {c φ : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (v : AddCircle (2*Real.pi))
    (hφ : (φ : Real.Angle) ≠ 0) :
    DifferentiableAt ℝ (fun y => boundaryCylinderPolePullback c v (Real.artanh c) y) φ := by
  let w := v + (φ : AddCircle (2*Real.pi))
  have hw : w ≠ v := by
    intro he
    apply hφ
    change (φ : AddCircle (2*Real.pi)) = 0
    exact add_left_cancel (show v + (φ : AddCircle (2*Real.pi)) = v + 0 by simpa [w] using he)
  have hh := (boundaryCylinderPoleFieldExtension_boundary_contDiffAt hc hc1 v w hw).differentiableAt
    (by simp)
  have hshift : HasDerivAt (fun y : ℝ => y-φ) 1 φ := by
    simpa using (hasDerivAt_id φ).sub_const φ
  have hh' : DifferentiableAt ℝ
      (fun y : ℝ => boundaryCylinderPoleFieldExtension c v
        (boundaryCylinderPoint c (w + ((y-φ : ℝ) : AddCircle (2*Real.pi))))) φ := by
    have h : DifferentiableAt ℝ (fun t : ℝ => boundaryCylinderPoleFieldExtension c v
        (boundaryCylinderPoint c (w+(t : AddCircle (2*Real.pi))))) ((fun y : ℝ => y-φ) φ) := by
      simpa using hh
    exact h.comp (f := fun y : ℝ => y-φ) φ hshift.differentiableAt
  apply hh'.congr_of_eventuallyEq
  filter_upwards [] with y
  rw [boundaryCylinderPolePullback, dite_eq_left le_rfl]
  congr 2
  dsimp [boundaryCylinderPoint, w]
  abel


end SteklovLean.Realization.Finite


