module

public import SteklovLean.Realization.Analytic.NeckGlobalPoissonMixedDefect

@[expose] public section

/-! Genuine joint continuity of the mixed-source integrand off the singular increment. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set MeasureTheory
local instance localInstance_7931529d_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem continuous_globalPoissonMixedDefect {α : ℝ≥0} (q : Source GlobalAngularCylinder α) :
    Continuous (fun p : Ioi (0 : ℝ) × GlobalAngularCylinder =>
      globalPoissonMixedDefect q p.2.1 p.1.val p.2.2) := by
  let : LocallyCompactSpace (Ioi (0 : ℝ)) := isOpen_Ioi.isLocallyClosed.locallyCompactSpace
  let X := Ioi (0 : ℝ) × GlobalAngularCylinder
  have hk : Continuous (fun p : X × AddCircle (2*Real.pi) =>
      circlePoissonAngularKernel (Real.exp (-p.1.1.val)) p.2) := by
    have hp : Continuous (fun p : X × AddCircle (2*Real.pi) => (Real.exp (-p.1.1.val),p.2)) := by
      dsimp [X]
      fun_prop
    have h := continuousOn_circlePoissonAngularKernel_joint.comp_continuous hp (fun p =>
      ⟨⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_neg_of_pos p.1.1.property)⟩,mem_univ _⟩)
    simpa only [Function.comp_def] using! h
  have hq : Continuous (fun p : X × AddCircle (2*Real.pi) =>
      values q (p.1.2.1-p.1.1.val,p.1.2.2-p.2)-values q (p.1.2.1+p.1.1.val,p.1.2.2-p.2)) := by
    exact ((values q).continuous.comp (by dsimp [X]; fun_prop)).sub
      ((values q).continuous.comp (by dsimp [X]; fun_prop))
  have hi := continuous_parametric_integral_of_continuous
    (f := fun p : X => fun y : AddCircle (2*Real.pi) => circlePoissonAngularKernel (Real.exp (-p.1.val)) y *
      (values q (p.2.1-p.1.val,p.2.2-y)-values q (p.2.1+p.1.val,p.2.2-y)))
    (μ := (AddCircle.haarAddCircle : Measure (AddCircle (2*Real.pi)))) (hk.mul hq) isCompact_univ
  simpa only [globalPoissonMixedDefect,circlePoissonAngularValue,Measure.restrict_univ,globalSourceAngularSlice,
    ContinuousMap.sub_apply,ContinuousMap.coe_mk] using! hi.div_const 2

theorem continuousOn_globalPoissonMixedDefect_increment {α : ℝ≥0}
    (q : Source GlobalAngularCylinder α) (s : ℝ) (θ : AddCircle (2*Real.pi)) :
    ContinuousOn (fun d => globalPoissonMixedDefect q s d θ) (Ioi (0 : ℝ)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h := (continuous_globalPoissonMixedDefect q).comp
    (show Continuous (fun d : Ioi (0 : ℝ) => (d,(s,θ))) from continuous_id.prodMk continuous_const)
  simpa only [Function.comp_def] using! h

end Steklov.Realization.Analytic.Neck
