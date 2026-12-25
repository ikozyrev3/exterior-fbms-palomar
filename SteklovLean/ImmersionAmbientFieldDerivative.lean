module

public import SteklovLean.ImmersionExtrinsicConnection

@[expose] public section

/-!
# Differentiating ambient fields along an immersion

This supplies the mixed Euclidean product rule needed to restrict the Hessian
of an ambient scalar to an immersed manifold.  One factor is an arbitrary
ambient-valued manifold map; the other is the actual pushforward of a tangent
section.
-/

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold Bundle RealInnerProductSpace

namespace SteklovLean.ImmersionAmbientFieldDerivative

open ImmersionCoordinates ImmersionGaussFormula ImmersionGaussTensoriality
open ImmersionExtrinsicConnection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]

/-- Coordinate expression of the vector-valued manifold derivative at the
centre of the source chart. -/
theorem mvfderiv_eq_fderivWithin_ambient {U : M → Ambient3} {p : M}
    (hU : MDifferentiableAt I 𝓘(ℝ, Ambient3) U p) :
    mvfderiv I U p =
      fderivWithin ℝ (fun y ↦ U ((extChartAt I p).symm y))
        (range I) (extChartAt I p p) := by
  have hmf : mfderiv I 𝓘(ℝ, Ambient3) U p =
      fderivWithin ℝ (writtenInExtChartAt I 𝓘(ℝ, Ambient3) p U)
        (range I) (extChartAt I p p) := by
    unfold mfderiv
    exact ite_eq_left hU
  unfold mvfderiv
  rw [hmf]
  apply ContinuousLinearMap.ext
  intro v
  rfl

/-- Euclidean product rule between an arbitrary ambient field along the
manifold and the ambient pushforward of a differentiable tangent section. -/
theorem mvfderiv_inner_ambientField_ambientPushforward
    [IsManifold I 2 M] [IsManifold I 1 M]
    (F : C2Immersion (M := M) I) (p : M)
    (U : M → Ambient3) (Y : ∀ q : M, TangentSpace I q)
    (hU : MDifferentiableAt I 𝓘(ℝ, Ambient3) U p)
    (hY : MDifferentiableAt I I.tangent
      (fun q ↦ (⟨q, Y q⟩ : TangentBundle I M)) p)
    (X : TangentSpace I p) :
    mvfderiv I
        (fun q ↦ inner ℝ (U q) (ambientPushforward F Y q)) p X =
      inner ℝ (U p) (ambientPushforwardDifferential F Y p X) +
        inner ℝ (mvfderiv I U p X) (ambientPushforward F Y p) := by
  let V := ambientPushforward F Y
  have hV : MDifferentiableAt I 𝓘(ℝ, Ambient3) V p :=
    ambientPushforward_mdifferentiableAt F p Y hY
  have hUc : DifferentiableWithinAt ℝ
      (fun y ↦ U ((extChartAt I p).symm y))
      (range I) (extChartAt I p p) := by
    have h := MDifferentiableAt.differentiableWithinAt_writtenInExtChartAt hU
    simpa [writtenInExtChartAt, Function.comp_def, chartAt_self_eq] using h
  have hVc : DifferentiableWithinAt ℝ
      (fun y ↦ V ((extChartAt I p).symm y))
      (range I) (extChartAt I p p) := by
    have h := MDifferentiableAt.differentiableWithinAt_writtenInExtChartAt hV
    simpa [writtenInExtChartAt, Function.comp_def, chartAt_self_eq] using h
  have hInnerChart : DifferentiableWithinAt ℝ
      (fun y ↦ inner ℝ (U ((extChartAt I p).symm y))
        (V ((extChartAt I p).symm y)))
      (range I) (extChartAt I p p) := hUc.inner ℝ hVc
  have hInner : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun q ↦ inner ℝ (U q) (V q)) p := by
    have hChartCont := hInnerChart.continuousWithinAt
    have hCont : ContinuousAt (fun q ↦ inner ℝ (U q) (V q)) p := by
      rw [← continuousWithinAt_univ]
      rw [continuousWithinAt_iff_source (I := I)]
      simpa [Function.comp_def] using hChartCont
    rw [mdifferentiableAt_iff]
    refine ⟨hCont, ?_⟩
    simpa [writtenInExtChartAt, Function.comp_def, chartAt_self_eq] using hInnerChart
  have hProduct :=
    (hUc.hasFDerivWithinAt.inner ℝ hVc.hasFDerivWithinAt).fderivWithin
      I.uniqueDiffWithinAt_image
  have hProductX := congrArg (fun L : E →L[ℝ] ℝ ↦ L (show E from X)) hProduct
  rw [SteklovLean.ChartDeriv.mvfderiv_eq_fderivWithin I hInner X]
  change
    (fderivWithin ℝ
      (fun y ↦ inner ℝ (U ((extChartAt I p).symm y))
        (V ((extChartAt I p).symm y)))
      (range I) (extChartAt I p p)) (show E from X) = _
  rw [hProductX]
  rw [← mvfderiv_eq_fderivWithin_ambient hU]
  rw [show fderivWithin ℝ (fun y ↦ V ((extChartAt I p).symm y))
      (range I) (extChartAt I p p) = ambientPushforwardDifferential F Y p by
    symm
    exact ambientPushforwardDifferential_eq_chartDerivative F p Y hV]
  rw [show (extChartAt I p).symm (extChartAt I p p) = p by simp]
  rfl

end SteklovLean.ImmersionAmbientFieldDerivative

section AxiomCheck


end AxiomCheck
