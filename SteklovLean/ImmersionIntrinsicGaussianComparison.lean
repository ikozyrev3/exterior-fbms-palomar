module

public import SteklovLean.SmoothMetricGaussianCurvature

@[expose] public section

/-! Identify the intrinsic Gaussian scalar with the existing immersion-induced scalar. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Module
open scoped ContDiff Manifold
namespace SteklovLean.ImmersionIntrinsicGaussianComparison
open ImmersionCoordinates ImmersionPullbackMetric ImmersionLeviCivita
open ImmersionSmoothLeviRegularity ImmersionGlobalNativeCurvatureRegularity
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
  (F : C2Immersion (M := M) I) (hF : ContMDiff I 𝓘(ℝ,Ambient3) ∞ F.toFun)

/-- Uniqueness identifies the actual intrinsic and immersion-induced curvature
commutators, including both nested connection derivatives. -/
theorem riemann_eq_native
    (X Y Z : ∀ p : M, TangentSpace I p)
    (hX : ContMDiff I (I.prod 𝓘(ℝ,E)) 2 (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ,E)) 2 (T% Y))
    (hZ : ContMDiff I (I.prod 𝓘(ℝ,E)) 2 (T% Z)) (p : M) :
  let g := smoothPullbackContMDiffRiemannianMetric F hF
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner,g.contMDiff.continuous,fun _ _ _ => rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _) :=
    ⟨g.inner,g.contMDiff.of_le (by simp),fun _ _ _ => rfl⟩
  letI : IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _) :=
    ⟨g.inner,g.contMDiff.of_le (by simp),fun _ _ _ => rfl⟩
  RiemannianCurvature.riemann I X Y Z p = globalNativeRiemann F X Y Z p := by
  let g := smoothPullbackContMDiffRiemannianMetric F hF
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner,g.contMDiff.continuous,fun _ _ _ => rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _) :=
    ⟨g.inner,g.contMDiff.of_le (by simp),fun _ _ _ => rfl⟩
  letI : IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _) :=
    ⟨g.inner,g.contMDiff.of_le (by simp),fun _ _ _ => rfl⟩
  let cov := RiemannianLeviCivita.connection (M := M) I
  have hagree (σ : ∀ q : M, TangentSpace I q) (q : M)
      (hσ : MDiffAt (T% σ) q) : cov σ q = inducedLeviConnection F σ q := by
    exact RiemannianLeviCivita.connection_agree_at I (inducedLeviConnection F)
      (inducedLeviConnection_metric F) (inducedLeviConnection_torsion_eq_zero F) hσ
  have hinner (V : ∀ q : M, TangentSpace I q) :
      (fun q => cov Z q (V q)) = (fun q => inducedLeviConnection F Z q (V q)) := by
    funext q
    rw [hagree Z q ((hZ q).mdifferentiableAt (by norm_num))]
  change cov (fun q => cov Z q (Y q)) p (X p) -
    cov (fun q => cov Z q (X q)) p (Y p) -
    cov Z p (VectorField.mlieBracket I X Y p) = _
  rw [hinner Y,hinner X,
    hagree _ p ((inducedLeviConnection_inner_contMDiff_one F hF Z Y hZ
      (hY.of_le (by norm_num)) p).mdifferentiableAt (by norm_num)),
    hagree _ p ((inducedLeviConnection_inner_contMDiff_one F hF Z X hZ
      (hX.of_le (by norm_num)) p).mdifferentiableAt (by norm_num)),
    hagree Z p ((hZ p).mdifferentiableAt (by norm_num))]
  rfl

/-- The new intrinsic scalar is exactly the previously proved original
Gaussian scalar for the genuine smooth immersion metric. -/
theorem scalar_eq_native (e : Basis (Fin 2) ℝ E) (p : M) :
    SmoothMetricGaussianCurvature.scalar I (smoothPullbackContMDiffRiemannianMetric F hF) e p =
      ImmersionNativeGaussianScalar.nativeGaussianScalar F e p := by
  let g := smoothPullbackContMDiffRiemannianMetric F hF
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner,g.contMDiff.continuous,fun _ _ _ => rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _) :=
    ⟨g.inner,g.contMDiff.of_le (by simp),fun _ _ _ => rfl⟩
  letI : IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _) :=
    ⟨g.inner,g.contMDiff.of_le (by simp),fun _ _ _ => rfl⟩
  let X := ImmersionNativeGaussianScalar.chosenFrame (I := I) p e 0
  let Y := ImmersionNativeGaussianScalar.chosenFrame (I := I) p e 1
  have hX := ImmersionNativeGaussianScalar.chosenFrame_smooth (I := I) p e 0
  have hY := ImmersionNativeGaussianScalar.chosenFrame_smooth (I := I) p e 1
  change RiemannianSectionalCurvature.sectionalQuotient I X Y p =
    ImmersionGlobalNativeSectionalQuotient.nativeSectionalQuotient F X Y p
  unfold RiemannianSectionalCurvature.sectionalQuotient RiemannianSectionalCurvature.metricNumerator
  rw [riemann_eq_native F hF X Y Y hX hY hY p]
  rfl
end SteklovLean.ImmersionIntrinsicGaussianComparison


