module

public import SteklovLean.Realization.Finite.OrientedTangentNormal

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.HigherCodimensionImmersionCoordinates
end SteklovLean.HigherCodimensionImmersionCoordinates
namespace SteklovLean.HigherCodimensionImmersionInducedMetric
end SteklovLean.HigherCodimensionImmersionInducedMetric

@[expose] public section

/-! Smooth normal construction from local oriented tangent frames.
The input contains actual tangent bases and their smooth immersed images,
never a normal field or a normal-existence conclusion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Bundle Manifold Set Filter
open scoped ContDiff Manifold RealInnerProductSpace Topology Matrix
namespace SteklovLean.Realization.Finite

theorem articleAmbientCross_contDiff :
    ContDiff ℝ ∞ (fun z : ExteriorAmbient × ExteriorAmbient ↦ articleAmbientCross z.1 z.2) := by
  have h₁ : ContDiff ℝ ∞ (fun z : ExteriorAmbient × ExteriorAmbient ↦ WithLp.ofLp z.1) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).contDiff.comp contDiff_fst
  have h₂ : ContDiff ℝ ∞ (fun z : ExteriorAmbient × ExteriorAmbient ↦ WithLp.ofLp z.2) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).contDiff.comp contDiff_snd
  have hc : ContDiff ℝ ∞ (fun z : ExteriorAmbient × ExteriorAmbient ↦
      crossProduct (WithLp.ofLp z.1) (WithLp.ofLp z.2)) := by
    apply contDiff_pi.mpr
    intro i
    have h₁i (j : Fin 3) :=
      (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) j).comp h₁
    have h₂i (j : Fin 3) :=
      (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) j).comp h₂
    fin_cases i <;> dsimp [cross_apply] <;> fun_prop
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp hc

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]


open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionInducedMetric


variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  [IsManifold (𝓡∂ 2) ∞ M]


end SteklovLean.Realization.Finite


