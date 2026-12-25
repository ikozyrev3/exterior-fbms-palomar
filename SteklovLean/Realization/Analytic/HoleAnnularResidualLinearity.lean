module

public import SteklovLean.Realization.Analytic.HoleCircularResidualCLM
public import SteklovLean.Realization.Analytic.HoleGlobalUnnormalizedResidualSource

@[expose] public section

/-! Exact additivity and scalar linearity of the actual physical annular
residual Sources. Mean-zero proofs are explicit and proof-irrelevant. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_8f47fa6b_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem residual_sourceProduct_add_right {X : Type*} [MetricSpace X] {α : ℝ≥0}
    (u v w : Source X α) : sourceProduct u (v+w)=sourceProduct u v+sourceProduct u w :=
  (sourceProductLinear u).map_add v w

theorem residual_sourceProduct_smul_right {X : Type*} [MetricSpace X] {α : ℝ≥0}
    (u v : Source X α) (a : ℝ) : sourceProduct u (a • v)=a • sourceProduct u v :=
  (sourceProductLinear u).map_smul a v

theorem holePhysicalSource_add {s : ℝ} (hs : 0<s) {α : ℝ≥0} (q r : Source HoleDyadicCylinder α) :
    holePhysicalSource hs (q+r)=holePhysicalSource hs q+holePhysicalSource hs r := by
  apply source_ext
  intro x
  rfl

theorem holePhysicalSource_smul {s : ℝ} (hs : 0<s) {α : ℝ≥0} (a : ℝ) (q : Source HoleDyadicCylinder α) :
    holePhysicalSource hs (a • q)=a • holePhysicalSource hs q := by
  apply source_ext
  intro x
  rfl

theorem holeJointFullCutoffResidualSource_add {R s : ℝ} (hR : 0<R) (hs : R≤s)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f g : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0)
    (hg : (∫ θ, g.val.1 θ ∂AddCircle.haarAddCircle)=0)
    (hfg : (∫ θ, (f+g).val.1 θ ∂AddCircle.haarAddCircle)=0)
    (br bθ V : Source HoleDyadicCylinder α) :
    holeJointFullCutoffResidualSource hR hs hα hα1 (f+g) hfg br bθ V=
      holeJointFullCutoffResidualSource hR hs hα hα1 f hf br bθ V+
      holeJointFullCutoffResidualSource hR hs hα hα1 g hg br bθ V := by
  apply source_ext
  intro p
  change values (holeJointFullCutoffResidualSource hR hs hα hα1 (f+g) hfg br bθ V) p=
    values (holeJointFullCutoffResidualSource hR hs hα hα1 f hf br bθ V) p+
    values (holeJointFullCutoffResidualSource hR hs hα hα1 g hg br bθ V) p
  rw [holeJointFullCutoffResidualSource_values,holeJointFullCutoffResidualSource_values,
    holeJointFullCutoffResidualSource_values,holeFullCutoffResidualSource_add]
  rfl

theorem holeJointFullCutoffResidualSource_smul {R s : ℝ} (hR : 0<R) (hs : R≤s)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (a : ℝ) (f : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0)
    (haf : (∫ θ, (a • f).val.1 θ ∂AddCircle.haarAddCircle)=0)
    (br bθ V : Source HoleDyadicCylinder α) :
    holeJointFullCutoffResidualSource hR hs hα hα1 (a • f) haf br bθ V=
      a • holeJointFullCutoffResidualSource hR hs hα hα1 f hf br bθ V := by
  apply source_ext
  intro p
  change values (holeJointFullCutoffResidualSource hR hs hα hα1 (a • f) haf br bθ V) p=
    a*values (holeJointFullCutoffResidualSource hR hs hα hα1 f hf br bθ V) p
  rw [holeJointFullCutoffResidualSource_values,holeJointFullCutoffResidualSource_values,
    holeFullCutoffResidualSource_smul]
  rfl

theorem holeGlobalUnnormalizedResidualSource_add {d R s : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (hR : 0<R) (hs : R≤s) (hs1 : s≤1)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f g : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0)
    (hg : (∫ θ, g.val.1 θ ∂AddCircle.haarAddCircle)=0)
    (hfg : (∫ θ, (f+g).val.1 θ ∂AddCircle.haarAddCircle)=0) :
    holeGlobalUnnormalizedResidualSource hd0 hd t hR hs hs1 hα hα1 (f+g) hfg=
      holeGlobalUnnormalizedResidualSource hd0 hd t hR hs hs1 hα hα1 f hf+
      holeGlobalUnnormalizedResidualSource hd0 hd t hR hs hs1 hα hα1 g hg := by
  unfold holeGlobalUnnormalizedResidualSource holeGlobalMetricNormalizedResidualSource
    holeGlobalPhysicalCutoffResidualSource holePhysicalNormalizedFullCutoffResidualSource
  rw [holeJointFullCutoffResidualSource_add hR hs hα hα1 f g hf hg hfg,smul_add,holePhysicalSource_add,
    residual_sourceProduct_add_right,smul_add]

theorem holeGlobalUnnormalizedResidualSource_smul {d R s : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (hR : 0<R) (hs : R≤s) (hs1 : s≤1)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (a : ℝ) (f : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0)
    (haf : (∫ θ, (a • f).val.1 θ ∂AddCircle.haarAddCircle)=0) :
    holeGlobalUnnormalizedResidualSource hd0 hd t hR hs hs1 hα hα1 (a • f) haf=
      a • holeGlobalUnnormalizedResidualSource hd0 hd t hR hs hs1 hα hα1 f hf := by
  unfold holeGlobalUnnormalizedResidualSource holeGlobalMetricNormalizedResidualSource
    holeGlobalPhysicalCutoffResidualSource holePhysicalNormalizedFullCutoffResidualSource
  rw [holeJointFullCutoffResidualSource_smul hR hs hα hα1 a f hf haf,smul_comm (s^2) a,
    holePhysicalSource_smul,residual_sourceProduct_smul_right,smul_comm (1/s^2) a]

end Steklov.Realization.Analytic
