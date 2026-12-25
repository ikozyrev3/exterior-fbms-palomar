module

public import SteklovLean.Realization.Analytic.HoleGlobalUnnormalizedResidualSource

@[expose] public section

/-! Exact vanishing on the closed exterior of the fixed cutoff, including
its boundary circle. No regularity at the inner cut is added. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_ef9ab9f6_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem filledRadialCutoffDerivative_zero_closed_exterior {r : ℝ} (hr : 2≤r) (n : ℕ) :
    filledRadialCutoffDerivative n r=0 := by
  have hc : IsClosed {x : ℝ | filledRadialCutoffDerivative n x=0} :=
    isClosed_eq (filledRadialCutoffDerivative_continuous n) continuous_const
  have hs : Ioi (2:ℝ)⊆{x : ℝ | filledRadialCutoffDerivative n x=0} := by
    intro x hx
    change 2<x at hx
    exact filledRadialCutoffDerivative_zero_outside (by rw [abs_of_pos (by linarith : 0<x)]; exact hx) n
  exact closure_minimal hs hc (by rw [closure_Ioi]; exact hr)

theorem holeFullCutoffResidualSource_zero_closed_exterior {R r : ℝ} (hR : 0<R) (hr : R≤r)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (br bθ V : Source (AddCircle (2*Real.pi)) α) (hr2 : 2≤r) :
    holeFullCutoffResidualSource hR hr hα hα1 f br bθ V=0 := by
  unfold holeFullCutoffResidualSource holeFixedCutoffResidualSource holePoissonCutoffResidualSource
  rw [filledRadialCutoffDerivative_zero_closed_exterior hr2 0,
    filledRadialCutoffDerivative_zero_closed_exterior hr2 1,
    filledRadialCutoffDerivative_zero_closed_exterior hr2 2]
  simp

theorem holePhysicalNormalizedFullCutoffResidualSource_zero_closed_exterior
    {R s : ℝ} (hR : 0<R) (hs : R≤s) {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0)
    (br bθ V : Source HoleDyadicCylinder α) (z : HolePhysicalAnnulus s) (hz : 2≤‖z.val‖) :
    values (holePhysicalNormalizedFullCutoffResidualSource hR hs hα hα1 f hf br bθ V) z=0 := by
  obtain ⟨p,rfl⟩ := (holePhysicalAnnulusHomeomorph (hR.trans_le hs)).surjective z
  have hr : 2≤s*p.1.val := by
    change 2≤‖holePolarPoint s p.1.val p.2‖ at hz
    rw [holePolarPoint_norm (hR.trans_le hs).le (by linarith [p.1.property.1])] at hz
    exact hz
  rw [holePhysicalNormalizedFullCutoffResidualSource_values,
    holeFullCutoffResidualSource_zero_closed_exterior hR _ hα hα1 f _ _ _ hr]
  simp [values]

theorem holeGlobalUnnormalizedResidualSource_zero_closed_exterior {d R s : ℝ}
    (hd0 : FilledRange d) (hd : d≤1/2) (t : Ici (filledDoublingA d)) (hR : 0<R) (hs : R≤s) (hs1 : s≤1)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0) (z : HolePhysicalAnnulus s) (hz : 2≤‖z.val‖) :
    values (holeGlobalUnnormalizedResidualSource hd0 hd t hR hs hs1 hα hα1 f hf) z=0 := by
  change (1/s^2)*(values _ z*values (holeGlobalPhysicalCutoffResidualSource hd0 hd t hR hs hα hα1 f hf) z)=0
  have he : values (holeGlobalPhysicalCutoffResidualSource hd0 hd t hR hs hα hα1 f hf) z=0 :=
    holePhysicalNormalizedFullCutoffResidualSource_zero_closed_exterior hR hs hα hα1 f hf _ _ _ z hz
  rw [he]
  ring

end Steklov.Realization.Analytic
