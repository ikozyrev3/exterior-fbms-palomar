module

public import SteklovLean.ImmersionGlobalNativeCurvatureRegularity
public import SteklovLean.ImmersionScalarLieBracket
public import SteklovLean.ImmersionSmoothLeviRegularity

@[expose] public section

/-!
# Third tensorial argument of the native induced-Levi curvature

The two Leibniz derivatives generated when the third field is multiplied
by a scalar cancel by the genuine manifold scalar Lie-bracket identity.
-/

noncomputable section
open Bundle Manifold VectorField
open scoped ContDiff Manifold

namespace SteklovLean.ImmersionGlobalNativeCurvatureThirdTensorial

open ImmersionCoordinates ImmersionLeviCivita
open ImmersionSmoothLeviRegularity
open ImmersionGlobalNativeCurvatureRegularity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]

set_option maxHeartbeats 800000 in
/-- The original induced-Levi commutator is pointwise linear over a C²
scalar in its third tangent field. -/
theorem globalNativeRiemann_smul_third
    (F : C2Immersion (M := M) I)
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    (X Y Z : ∀ p : M, TangentSpace I p)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y))
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Z))
    (p : M) :
    globalNativeRiemann F X Y (f • Z) p =
      f p • globalNativeRiemann F X Y Z p := by
  let cov := inducedLeviConnection F
  let U : ∀ q : M, TangentSpace I q := fun q => cov Z q (Y q)
  let V : ∀ q : M, TangentSpace I q := fun q => cov Z q (X q)
  let a : M → ℝ := fun q => mvfderiv I f q (Y q)
  let b : M → ℝ := fun q => mvfderiv I f q (X q)
  have hUd : MDiffAt (T% U) p :=
    ((inducedLeviConnection_inner_contMDiff_one F hF Z Y hZ
      (hY.of_le (by norm_num))) p).mdifferentiableAt (by norm_num)
  have hVd : MDiffAt (T% V) p :=
    ((inducedLeviConnection_inner_contMDiff_one F hF Z X hZ
      (hX.of_le (by norm_num))) p).mdifferentiableAt (by norm_num)
  have had : MDiffAt a p :=
    (LocalMetricGradient.directional_contMDiffAt I isOpen_univ hf.contMDiffOn
      (Set.mem_univ p) Y ((hY p).of_le (by norm_num))).mdifferentiableAt (by norm_num)
  have hbd : MDiffAt b p :=
    (LocalMetricGradient.directional_contMDiffAt I isOpen_univ hf.contMDiffOn
      (Set.mem_univ p) X ((hX p).of_le (by norm_num))).mdifferentiableAt (by norm_num)
  have hfd : MDiffAt f p := (hf p).mdifferentiableAt (by norm_num)
  have hXd : MDiffAt (T% X) p := (hX p).mdifferentiableAt (by norm_num)
  have hYd : MDiffAt (T% Y) p := (hY p).mdifferentiableAt (by norm_num)
  have hZd : MDiffAt (T% Z) p := (hZ p).mdifferentiableAt (by norm_num)
  have hinnerY : (fun q => cov (f • Z) q (Y q)) = f • U + a • Z := by
    funext q
    have h := cov.isCovariantDerivativeOn.leibniz
      ((hZ q).mdifferentiableAt (by norm_num))
      ((hf q).mdifferentiableAt (by norm_num))
    have h' := congrArg (fun L : TangentSpace I q →L[ℝ] TangentSpace I q => L (Y q)) h
    simpa [U, a] using h'
  have hinnerX : (fun q => cov (f • Z) q (X q)) = f • V + b • Z := by
    funext q
    have h := cov.isCovariantDerivativeOn.leibniz
      ((hZ q).mdifferentiableAt (by norm_num))
      ((hf q).mdifferentiableAt (by norm_num))
    have h' := congrArg (fun L : TangentSpace I q →L[ℝ] TangentSpace I q => L (X q)) h
    simpa [V, b] using h'
  have houterY := cov.isCovariantDerivativeOn.add
    (hfd.smul_section hUd) (had.smul_section hZd)
  have houterX := cov.isCovariantDerivativeOn.add
    (hfd.smul_section hVd) (hbd.smul_section hZd)
  have hleibFU := cov.isCovariantDerivativeOn.leibniz hUd hfd
  have hleibFV := cov.isCovariantDerivativeOn.leibniz hVd hfd
  have hleibAZ := cov.isCovariantDerivativeOn.leibniz hZd had
  have hleibBZ := cov.isCovariantDerivativeOn.leibniz hZd hbd
  have hleibZ := cov.isCovariantDerivativeOn.leibniz hZd hfd
  have hscalar := ImmersionScalarLieBracket.scalar_commutator_eq_mlieBracket
    F hf X Y p hXd hYd
  unfold globalNativeRiemann
  change cov (fun q => cov (f • Z) q (Y q)) p (X p) -
      cov (fun q => cov (f • Z) q (X q)) p (Y p) -
      cov (f • Z) p (VectorField.mlieBracket I X Y p) =
    f p • (cov U p (X p) - cov V p (Y p) -
      cov Z p (VectorField.mlieBracket I X Y p))
  rw [hinnerY, hinnerX, houterY, houterX,
    hleibFU, hleibFV, hleibAZ, hleibBZ, hleibZ]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  change (f p • cov U p (X p) + mvfderiv I f p (X p) • U p +
        (a p • cov Z p (X p) + mvfderiv I a p (X p) • Z p)) -
      (f p • cov V p (Y p) + mvfderiv I f p (Y p) • V p +
        (b p • cov Z p (Y p) + mvfderiv I b p (Y p) • Z p)) -
      (f p • cov Z p (VectorField.mlieBracket I X Y p) +
        mvfderiv I f p (VectorField.mlieBracket I X Y p) • Z p) =
    f p • (cov U p (X p) - cov V p (Y p) -
      cov Z p (VectorField.mlieBracket I X Y p))
  dsimp only [a, b, U, V] at hscalar ⊢
  rw [← hscalar]
  module

end SteklovLean.ImmersionGlobalNativeCurvatureThirdTensorial


