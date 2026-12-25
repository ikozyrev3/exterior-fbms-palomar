module

public import SteklovLean.ImmersionGlobalNativeCurvatureGL2

@[expose] public section

/-!
# Germ locality of the actual induced-Levi curvature commutator

The native Riemann operator is unchanged when its supplied global C2
fields are replaced by fields agreeing on a neighbourhood of the point.
This is the locality bridge needed to use globally cut-off chart fields.
-/

noncomputable section
open Bundle Manifold VectorField Filter
open scoped ContDiff Manifold Topology

namespace SteklovLean.ImmersionGlobalNativeCurvatureGerm

open ImmersionCoordinates ImmersionLeviCivita
open ImmersionSmoothLeviRegularity
open ImmersionGlobalNativeCurvatureRegularity
open ImmersionGlobalNativeSectionalQuotient
open ImmersionGlobalNativeCurvatureGL2
open ImmersionPullbackMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]

set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-- Locality of once-covariantly-differentiated tangent fields. -/
theorem inducedLevi_inner_eventuallyEq
    (F : C2Immersion (M := M) I)
    (Z Z' Y Y' : ∀ q : M, TangentSpace I q)
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Z))
    (hZ' : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Z'))
    (p : M) (hZe : Z =ᶠ[𝓝 p] Z') (hYe : Y =ᶠ[𝓝 p] Y') :
    (fun q => inducedLeviConnection F Z q (Y q)) =ᶠ[𝓝 p]
      (fun q => inducedLeviConnection F Z' q (Y' q)) := by
  let cov := inducedLeviConnection F
  filter_upwards [hZe.eventuallyEq_nhds, hYe] with q hZq hYq
  have hcov : cov Z q = cov Z' q :=
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((hZ q).mdifferentiableAt (by norm_num))
      ((hZ' q).mdifferentiableAt (by norm_num)) Filter.univ_mem hZq
  change cov Z q (Y q) = cov Z' q (Y' q)
  rw [hcov, hYq]

/-- The actual global native Riemann commutator depends only on the
germs of its three C2 tangent fields at the point. -/
theorem globalNativeRiemann_congr_of_eventuallyEq
    (F : C2Immersion (M := M) I)
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun)
    (X X' Y Y' Z Z' : ∀ q : M, TangentSpace I q)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X))
    (hX' : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X'))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y))
    (hY' : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y'))
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Z))
    (hZ' : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Z'))
    (p : M)
    (hXe : X =ᶠ[𝓝 p] X') (hYe : Y =ᶠ[𝓝 p] Y')
    (hZe : Z =ᶠ[𝓝 p] Z') :
    globalNativeRiemann F X Y Z p =
      globalNativeRiemann F X' Y' Z' p := by
  let cov := inducedLeviConnection F
  let A : ∀ q : M, TangentSpace I q := fun q => cov Z q (Y q)
  let A' : ∀ q : M, TangentSpace I q := fun q => cov Z' q (Y' q)
  let B : ∀ q : M, TangentSpace I q := fun q => cov Z q (X q)
  let B' : ∀ q : M, TangentSpace I q := fun q => cov Z' q (X' q)
  have hAe : A =ᶠ[𝓝 p] A' :=
    inducedLevi_inner_eventuallyEq F Z Z' Y Y' hZ hZ' p hZe hYe
  have hBe : B =ᶠ[𝓝 p] B' :=
    inducedLevi_inner_eventuallyEq F Z Z' X X' hZ hZ' p hZe hXe
  have hA : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% A) :=
    inducedLeviConnection_inner_contMDiff_one F hF Z Y hZ
      (hY.of_le (by norm_num))
  have hA' : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% A') :=
    inducedLeviConnection_inner_contMDiff_one F hF Z' Y' hZ'
      (hY'.of_le (by norm_num))
  have hB : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% B) :=
    inducedLeviConnection_inner_contMDiff_one F hF Z X hZ
      (hX.of_le (by norm_num))
  have hB' : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% B') :=
    inducedLeviConnection_inner_contMDiff_one F hF Z' X' hZ'
      (hX'.of_le (by norm_num))
  have hcovA : cov A p = cov A' p :=
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((hA p).mdifferentiableAt (by norm_num))
      ((hA' p).mdifferentiableAt (by norm_num)) Filter.univ_mem hAe
  have hcovB : cov B p = cov B' p :=
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((hB p).mdifferentiableAt (by norm_num))
      ((hB' p).mdifferentiableAt (by norm_num)) Filter.univ_mem hBe
  have hcovZ : cov Z p = cov Z' p :=
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((hZ p).mdifferentiableAt (by norm_num))
      ((hZ' p).mdifferentiableAt (by norm_num)) Filter.univ_mem hZe
  have hbr : VectorField.mlieBracket I X Y p =
      VectorField.mlieBracket I X' Y' p :=
    hXe.mlieBracket_vectorField_eq hYe
  change cov A p (X p) - cov B p (Y p) -
    cov Z p (VectorField.mlieBracket I X Y p) =
      cov A' p (X' p) - cov B' p (Y' p) -
    cov Z' p (VectorField.mlieBracket I X' Y' p)
  rw [hcovA, hcovB, hcovZ, hXe.self_of_nhds,
    hYe.self_of_nhds, hbr]

/-- The actual sectional numerator depends only on germs of its two
supplied C2 tangent fields. -/
theorem nativeMetricNumerator_congr_of_eventuallyEq
    (F : C2Immersion (M := M) I)
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun)
    (X X' Y Y' : ∀ q : M, TangentSpace I q)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X))
    (hX' : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X'))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y))
    (hY' : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y'))
    (p : M) (hXe : X =ᶠ[𝓝 p] X') (hYe : Y =ᶠ[𝓝 p] Y') :
    nativeMetricNumerator F X Y p = nativeMetricNumerator F X' Y' p := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M => TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  change inner ℝ (globalNativeRiemann F X Y Y p) (X p) =
    inner ℝ (globalNativeRiemann F X' Y' Y' p) (X' p)
  rw [globalNativeRiemann_congr_of_eventuallyEq F hF X X' Y Y' Y Y'
    hX hX' hY hY' hY hY' p hXe hYe hYe, hXe.self_of_nhds]

/-- The actual induced Gram determinant is likewise germ-local. -/
theorem nativeGramDet_congr_of_eventuallyEq
    (F : C2Immersion (M := M) I)
    (X X' Y Y' : ∀ q : M, TangentSpace I q)
    (p : M) (hXe : X =ᶠ[𝓝 p] X') (hYe : Y =ᶠ[𝓝 p] Y') :
    nativeGramDet F X Y p = nativeGramDet F X' Y' p := by
  have hx := hXe.self_of_nhds
  have hy := hYe.self_of_nhds
  simp only [nativeGramDet, hx, hy]

/-- The native sectional quotient can be evaluated using any pair of
C2 fields with the same germs. -/
theorem nativeSectionalQuotient_congr_of_eventuallyEq
    (F : C2Immersion (M := M) I)
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun)
    (X X' Y Y' : ∀ q : M, TangentSpace I q)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X))
    (hX' : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X'))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y))
    (hY' : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y'))
    (p : M) (hXe : X =ᶠ[𝓝 p] X') (hYe : Y =ᶠ[𝓝 p] Y') :
    nativeSectionalQuotient F X Y p = nativeSectionalQuotient F X' Y' p := by
  rw [nativeSectionalQuotient, nativeSectionalQuotient,
    nativeMetricNumerator_congr_of_eventuallyEq F hF X X' Y Y'
      hX hX' hY hY' p hXe hYe,
    nativeGramDet_congr_of_eventuallyEq F X X' Y Y' p hXe hYe]

/-- The exact GL2 invariance law only needs the frame-transition
formula near the chosen point, not globally. The four scalar coefficient
functions are global C2 representatives of that local transition. -/
theorem nativeSectionalQuotient_localGL2
    (F : C2Immersion (M := M) I)
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun)
    (a b c d : M → ℝ)
    (ha : ContMDiff I 𝓘(ℝ, ℝ) 2 a)
    (hb : ContMDiff I 𝓘(ℝ, ℝ) 2 b)
    (hc : ContMDiff I 𝓘(ℝ, ℝ) 2 c)
    (hd : ContMDiff I 𝓘(ℝ, ℝ) 2 d)
    (X Y U V : ∀ q : M, TangentSpace I q)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y))
    (hU : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% U))
    (hV : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% V))
    (p : M)
    (hUe : U =ᶠ[𝓝 p] (a • X + b • Y))
    (hVe : V =ᶠ[𝓝 p] (c • X + d • Y))
    (hdet : a p * d p - b p * c p ≠ 0) :
    nativeSectionalQuotient F U V p = nativeSectionalQuotient F X Y p := by
  have hAX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% (a • X)) := ha.smul_section hX
  have hBY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% (b • Y)) := hb.smul_section hY
  have hCX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% (c • X)) := hc.smul_section hX
  have hDY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% (d • Y)) := hd.smul_section hY
  calc
    nativeSectionalQuotient F U V p =
        nativeSectionalQuotient F (a • X + b • Y) (c • X + d • Y) p :=
      nativeSectionalQuotient_congr_of_eventuallyEq F hF U
        (a • X + b • Y) V (c • X + d • Y) hU
        (hAX.add_section hBY) hV (hCX.add_section hDY) p hUe hVe
    _ = nativeSectionalQuotient F X Y p :=
      nativeSectionalQuotient_linearCombination F hF a b c d ha hb hc hd
        X Y hX hY p hdet

end SteklovLean.ImmersionGlobalNativeCurvatureGerm


