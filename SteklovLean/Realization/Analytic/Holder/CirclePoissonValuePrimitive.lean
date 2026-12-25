module

public import SteklovLean.Realization.Analytic.Holder.CirclePoissonClosedRadial
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonSemigroup

@[expose] public section

/-! # Actual Poisson value differentiation in the continuous-circle norm -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic.Holder
open Set MeasureTheory
local instance localInstance_2f0b0e5f_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def poissonJetValuePrimitive {α : ℝ≥0} (f : CircleC2Jet α) :
    C(ℝ, C(AddCircle (2 * Real.pi), ℝ)) :=
  ⟨fun t => f.val.1 + ∫ s in (0 : ℝ)..t, poissonJetRadialPrimitive f s,
    continuous_const.add (intervalIntegral.continuous_primitive
      (fun a b => (poissonJetRadialPrimitive f).continuous.intervalIntegrable a b) 0)⟩

theorem hasDerivAt_poissonJetValuePrimitive {α : ℝ≥0} (f : CircleC2Jet α) (t : ℝ) :
    HasDerivAt (poissonJetValuePrimitive f) (poissonJetRadialPrimitive f t) t := by
  have hc := (poissonJetRadialPrimitive f).continuous
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add f.val.1

theorem poissonJetValuePrimitive_eq {α : ℝ≥0} (f : CircleC2Jet α) (t : Ici (0 : ℝ)) :
    poissonJetValuePrimitive f t.val = (halfCylinderPoisson f.val.1).curry t := by
  ext θ
  have hc : Continuous (fun x : ℝ => poissonJetRadialPrimitive f x θ) :=
    (continuous_eval_const θ).comp (poissonJetRadialPrimitive f).continuous
  let R : ℝ → Ici (0 : ℝ) := fun x => ⟨max x 0, le_max_right x 0⟩
  have hR : Continuous R := (continuous_id.max continuous_const).subtype_mk _
  have hcont : ContinuousOn (fun x : ℝ => logarithmicPoissonValue f.val.1 x θ) (Icc 0 t.val) := by
    apply (((continuous_eval_const θ).comp ((halfCylinderPoisson f.val.1).curry.continuous.comp hR)).continuousOn).congr
    intro x hx
    change logarithmicPoissonValue f.val.1 x θ = halfCylinderPoisson f.val.1 (R x, θ)
    change logarithmicPoissonValue f.val.1 x θ = logarithmicPoissonValue f.val.1 (max x 0) θ
    rw [max_eq_left hx.1]
  have hd (x : ℝ) (hx : x ∈ Ioo 0 t.val) :
      HasDerivAt (fun y : ℝ => logarithmicPoissonValue f.val.1 y θ)
        (poissonJetRadialPrimitive f x θ) x := by
    have he := halfCylinderPoissonJetRadial_eq f ⟨x, by exact hx.1.le⟩ hx.1 θ
    change poissonJetRadialPrimitive f x θ = logarithmicPoissonRadial f.val.1 x θ at he
    rw [he]
    exact hasDerivAt_logarithmicPoissonValue f.val.1 hx.1 θ
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.property hcont hd
    (hc.intervalIntegrable 0 t.val)
  have hEval := (ContinuousMap.evalCLM (R := ℝ) θ).intervalIntegral_comp_comm (μ := volume)
    ((poissonJetRadialPrimitive f).continuous.intervalIntegrable 0 t.val)
  have hz : logarithmicPoissonValue f.val.1 0 θ = f.val.1 θ := by
    change circlePoissonFamily (Real.exp (-(0 : ℝ))) f.val.1 θ = _
    simp
  change f.val.1 θ + (∫ s in (0 : ℝ)..t.val, poissonJetRadialPrimitive f s) θ =
    logarithmicPoissonValue f.val.1 t.val θ
  change (∫ s in (0 : ℝ)..t.val, poissonJetRadialPrimitive f s θ) =
    (∫ s in (0 : ℝ)..t.val, poissonJetRadialPrimitive f s) θ at hEval
  rw [← hEval, hFTC, hz]
  ring


end Steklov.Realization.Analytic.Holder
