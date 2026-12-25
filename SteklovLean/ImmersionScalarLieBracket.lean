module

public import SteklovLean.ScalarInducedHessianSymmetry

@[expose] public section

/-!
# Scalar Lie-bracket identity for the actual induced connection

The symmetric scalar Hessian and the torsion-free induced Levi--Civita
connection identify the commutator of directional derivatives with the
directional derivative along the genuine manifold Lie bracket.  The fields
need only be differentiable at the point; the scalar is globally C².
-/

noncomputable section
open Bundle Manifold VectorField
open scoped ContDiff Manifold

namespace SteklovLean.ImmersionScalarLieBracket

open ImmersionCoordinates ImmersionPullbackMetric ImmersionLeviCivita

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]

set_option linter.style.haveILetI false in
/-- The genuine manifold identity `X(Yf)-Y(Xf)=[X,Y]f` for the metric
induced by an immersion.  It holds at boundary points as well as in the
interior, because the existing scalar Hessian symmetry is global. -/
theorem scalar_commutator_eq_mlieBracket
    (F : C2Immersion (M := M) I) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    (X Y : ∀ p : M, TangentSpace I p) (p : M)
    (hX : MDiffAt (T% X) p) (hY : MDiffAt (T% Y) p) :
    mvfderiv I (fun q => mvfderiv I f q (Y q)) p (X p) -
      mvfderiv I (fun q => mvfderiv I f q (X q)) p (Y p) =
        mvfderiv I f p (VectorField.mlieBracket I X Y p) := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M => TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun q : M => TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 E
      (fun q : M => TangentSpace I q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩
  let cov := inducedLeviConnection F
  have hgrad : MDiffAt (T% (ContGrad.grad I f)) p :=
    (LocalMetricGradient.grad_contMDiffAt I isOpen_univ hf.contMDiffOn
      (Set.mem_univ p)).mdifferentiableAt (by norm_num)
  have hfirst := MetricHessianDirectional.inner_hessian_eq I cov
    (inducedLeviConnection_metric F) f X Y p hX hY hgrad
  have hsecond := MetricHessianDirectional.inner_hessian_eq I cov
    (inducedLeviConnection_metric F) f Y X p hY hX hgrad
  have hsymm := ScalarInducedHessianSymmetry.inner_hessian_symm F hf p (X p) (Y p)
  have htorsion := (CovariantDerivative.torsion_eq_zero_iff cov).mp
    (inducedLeviConnection_torsion_eq_zero F) hX hY
  dsimp only at hsymm
  change cov Y p (X p) - cov X p (Y p) =
    VectorField.mlieBracket I X Y p at htorsion
  rw [← htorsion]
  rw [map_sub]
  linarith [hfirst, hsecond, hsymm]

end SteklovLean.ImmersionScalarLieBracket


