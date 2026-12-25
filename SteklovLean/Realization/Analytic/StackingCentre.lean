module

public import SteklovLean.Realization.Analytic.FullCentre

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **prop:operator, the interpolated surface of the stacking near a mark.** `stacking_centre_height`: over the half ring of the cut at a mark the surface which is the plateau
`B ± gap` for `|x| ≤ 3 √τ`, the sheet for `|x| ≥ 4 √τ` and their interpolation between, in the recentred frame of the bridge, is the normal graph over the critical catenoid of a function
bounded by `C τ |log τ|` with three derivatives up to the edge. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.ForceBallField
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.InitialError
namespace Steklov.Realization.Analytic.Collar
open Jets
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false


/-- The weight of the interpolation is even across the edge. -/
theorem cutWeight_even (w : ℂ) (w0 : w.re = 0) : fderiv ℝ cutWeight w 1 = 0 := by
  have d := (cutWeight_smooth.differentiable (by simp) w).hasFDerivAt
  have l1 : HasDerivAt (fun s : ℝ => w + (s : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt.const_add w
  have l2 : HasDerivAt (fun s : ℝ => w - (s : ℂ)) (-1) 0 := Complex.ofRealCLM.hasDerivAt.const_sub w
  have e1 : HasDerivAt (fun s : ℝ => cutWeight (w + (s : ℂ))) (fderiv ℝ cutWeight w 1) 0 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) d l1 (by simp)
  have e2 : HasDerivAt (fun s : ℝ => cutWeight (w - (s : ℂ))) (fderiv ℝ cutWeight w (-1)) 0 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) d l2 (by simp)
  have e3 : (fun s : ℝ => cutWeight (w - (s : ℂ))) = fun s : ℝ => cutWeight (w + (s : ℂ)) := by
    funext s
    unfold cutWeight articlePregluingRadialWeight articlePregluingRadiusSq
    simp [w0]
  rw [e3] at e2
  have := e1.unique e2
  rw [map_neg] at this
  linarith

/-- The sheet of the stacking next to the mark on the side `sign`: the interface `i` lies between the sheets `i` and `i + 1`. -/
def stackSide (i : ℕ) (sign : ℝ) : ℕ := if sign < 0 then i else i + 1


end Steklov.Realization.Analytic.Collar
