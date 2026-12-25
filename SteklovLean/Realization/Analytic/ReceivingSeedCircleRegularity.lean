module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.MeasureTheory.Measure.Complex
public import SteklovLean.Realization.Analytic.FilledSeedExteriorRegularity
public import SteklovLean.Realization.Analytic.HomogeneousCutNormalIdentity

@[expose] public section

/-! Exact source-coordinate exterior condition gives true native C²
regularity at every point of the physical receiving circle. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_3cd5960a_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem receivingCircle_source_point (k0 k1 S : ℝ) (base0 base1 : ℝ×ℝ)
    (θ : AddCircle (2*Real.pi)) :
    Complex.equivRealProdCLM.symm
      (k0 • (filledPhysicalRadialCurve k1 base1 θ S-base0))=
    Complex.equivRealProdCLM.symm (k0 • (base1-base0))+holePolarPoint ((k0/k1)*S) 1 θ := by
  apply Complex.ext
  · change k0*(base1.1+(S*1*circleCosine (2*Real.pi) 1 θ)/k1-base0.1)=
      k0*(base1.1-base0.1)+((k0/k1)*S)*1*circleCosine (2*Real.pi) 1 θ
    ring
  · change k0*(base1.2+(S*1*circleSine (2*Real.pi) 1 θ)/k1-base0.2)=
      k0*(base1.2-base0.2)+((k0/k1)*S)*1*circleSine (2*Real.pi) 1 θ
    ring

theorem filledPhysicalPeriodizedSeed_receiving_circle_contDiffAt {d k1 R S b : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hR : 0<R) (hb : R<b)
    (t0 : Ici (filledDoublingA d)) (θ0 : ℝ) (base1 : ℝ×ℝ) (f : CircleC2Jet α)
    (hout : ∀ (θ : AddCircle (2*Real.pi)) (n : ℤ),
      b≤‖Complex.equivRealProdCLM.symm (filledDoublingScale d t0.val • (base1-(t0.val,θ0)))+
        holePolarPoint ((filledDoublingScale d t0.val/k1)*S) 1 θ+
        (((n : ℝ)*(2*Real.pi*filledDoublingScale d t0.val) : ℝ) : ℂ)*Complex.I‖)
    (θ : AddCircle (2*Real.pi)) :
    ContDiffAt ℝ 2 (filledPhysicalPeriodizedSeed t0 θ0 R f)
      (filledPhysicalRadialCurve k1 base1 θ S) := by
  apply filledPhysicalPeriodizedSeed_contDiffAt_exterior hd0 hd hR t0 θ0 f
  intro n
  have he := receivingCircle_source_point (filledDoublingScale d t0.val) k1 S (t0.val,θ0) base1 θ
  change (⟨filledDoublingScale d t0.val*((filledPhysicalRadialCurve k1 base1 θ S).1-t0.val),
    filledDoublingScale d t0.val*((filledPhysicalRadialCurve k1 base1 θ S).2-θ0)⟩ : ℂ)=_ at he
  rw [he]
  exact hb.trans_le (hout θ n)

end Steklov.Realization.Analytic
