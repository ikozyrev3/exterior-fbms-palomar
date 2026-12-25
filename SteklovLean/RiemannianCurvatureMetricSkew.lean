module

public import SteklovLean.RiemannianCurvatureTensorial

@[expose] public section

/-! Metric skew-symmetry of actual intrinsic Riemann curvature. -/
noncomputable section
set_option autoImplicit false
open Bundle Manifold
open scoped ContDiff Manifold
namespace SteklovLean.RiemannianCurvatureMetricSkew
open RiemannianLeviCivita RiemannianLeviRegularity RiemannianCurvature
open Set VectorField RiemannianCurvatureTensorial
open scoped RealInnerProductSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 2 E (fun p : M ↦ TangentSpace I p)]

/-- Scalar metric pairings preserve section regularity, using the actual
bilinear metric section so the tangent norm instances remain explicit. -/
theorem inner_contMDiff (n : ℕ∞ω)
    [IsContMDiffRiemannianBundle I n E (fun p : M => TangentSpace I p)]
    (U V : ∀ p : M, TangentSpace I p)
    (hU : ContMDiff I (I.prod 𝓘(ℝ,E)) n (T% U))
    (hV : ContMDiff I (I.prod 𝓘(ℝ,E)) n (T% V)) :
    ContMDiff I 𝓘(ℝ,ℝ) n (fun p => inner ℝ (U p) (V p)) := by
  obtain ⟨g,hg,heq⟩ := IsContMDiffRiemannianBundle.exists_contMDiff
    (IB := I) (n := n) (F := E) (E := fun p : M => TangentSpace I p)
  have hpair := hg.clm_bundle_apply₂ hU hV
  intro q
  have hq := hpair q
  rw [Bundle.contMDiffAt_section] at hq
  simpa [← heq,Bundle.Trivial.fiberBundle_trivializationAt'] using hq

set_option maxHeartbeats 800000 in
set_option linter.style.haveILetI false in
/-- The intrinsic curvature operator is skew-adjoint with respect to the
actual intrinsic metric. -/
theorem riemann_metric_skew
    (X Y Z W : ∀ p : M, TangentSpace I p)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y))
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Z))
    (hW : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% W))
    (p : M) :
    inner ℝ (riemann I X Y Z p) (W p) +
      inner ℝ (Z p) (riemann I X Y W p) = 0 := by
  let cov := connection (M := M) I
  let A : ∀ q : M, TangentSpace I q := fun q => cov Z q (Y q)
  let B : ∀ q : M, TangentSpace I q := fun q => cov W q (Y q)
  let C : ∀ q : M, TangentSpace I q := fun q => cov Z q (X q)
  let D : ∀ q : M, TangentSpace I q := fun q => cov W q (X q)
  let s : M → ℝ := fun q => inner ℝ (Z q) (W q)
  have hs : ContMDiff I 𝓘(ℝ, ℝ) 2 s :=
    inner_contMDiff I 2 Z W hZ hW
  have hA : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% A) :=
    connection_inner_contMDiff_one I Z Y hZ (hY.of_le (by norm_num))
  have hB : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% B) :=
    connection_inner_contMDiff_one I W Y hW (hY.of_le (by norm_num))
  have hC : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% C) :=
    connection_inner_contMDiff_one I Z X hZ (hX.of_le (by norm_num))
  have hD : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% D) :=
    connection_inner_contMDiff_one I W X hW (hX.of_le (by norm_num))
  have hm : TangentContorsion.TangentMetricCompatible cov :=
    connection_metric I
  have hy (q : M) : mvfderiv I s q (Y q) =
      inner ℝ (A q) (W q) + inner ℝ (Z q) (B q) := by
    simpa [s, A, B] using (TangentContorsion.tangentMetricCompatible_iff cov).mp hm
      (X := Y) (σ := Z) (τ := W)
      ((hY q).mdifferentiableAt (by norm_num))
      ((hZ q).mdifferentiableAt (by norm_num))
      ((hW q).mdifferentiableAt (by norm_num))
  have hx (q : M) : mvfderiv I s q (X q) =
      inner ℝ (C q) (W q) + inner ℝ (Z q) (D q) := by
    simpa [s, C, D] using (TangentContorsion.tangentMetricCompatible_iff cov).mp hm
      (X := X) (σ := Z) (τ := W)
      ((hX q).mdifferentiableAt (by norm_num))
      ((hZ q).mdifferentiableAt (by norm_num))
      ((hW q).mdifferentiableAt (by norm_num))
  have hbracketC1 : ContMDiff I (I.prod 𝓘(ℝ, E)) 1
      (T% (VectorField.mlieBracket I X Y)) := by
    letI : IsManifold I (2 + 1) M := by norm_num; infer_instance
    letI : IsManifold I (minSmoothness ℝ 2) M := by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
    intro q
    exact (hX q).mlieBracket_vectorField (hY q) (by norm_num)
  have hbracket : MDiffAt (T% (VectorField.mlieBracket I X Y)) p :=
    (hbracketC1 p).mdifferentiableAt (by norm_num)
  have hbr := (TangentContorsion.tangentMetricCompatible_iff cov).mp hm
    (X := VectorField.mlieBracket I X Y) (σ := Z) (τ := W)
    (x := p) hbracket ((hZ p).mdifferentiableAt (by norm_num))
    ((hW p).mdifferentiableAt (by norm_num))
  have hscalar := scalar_commutator_eq_mlieBracket
    I hs X Y p ((hX p).mdifferentiableAt (by norm_num))
      ((hY p).mdifferentiableAt (by norm_num))
  have hAW : MDiffAt (fun q => inner ℝ (A q) (W q)) p :=
    ((inner_contMDiff I 1 A W hA (hW.of_le (by norm_num))) p).mdifferentiableAt (by norm_num)
  have hZB : MDiffAt (fun q => inner ℝ (Z q) (B q)) p :=
    ((inner_contMDiff I 1 Z B (hZ.of_le (by norm_num)) hB) p).mdifferentiableAt (by norm_num)
  have hCW : MDiffAt (fun q => inner ℝ (C q) (W q)) p :=
    ((inner_contMDiff I 1 C W hC (hW.of_le (by norm_num))) p).mdifferentiableAt (by norm_num)
  have hZD : MDiffAt (fun q => inner ℝ (Z q) (D q)) p :=
    ((inner_contMDiff I 1 Z D (hZ.of_le (by norm_num)) hD) p).mdifferentiableAt (by norm_num)
  have hyfun : (fun q => mvfderiv I s q (Y q)) =
      (fun q => inner ℝ (A q) (W q) + inner ℝ (Z q) (B q)) := funext hy
  have hxfun : (fun q => mvfderiv I s q (X q)) =
      (fun q => inner ℝ (C q) (W q) + inner ℝ (Z q) (D q)) := funext hx
  rw [hyfun, hxfun] at hscalar
  simp only [mvfderiv_fun_add hAW hZB, mvfderiv_fun_add hCW hZD] at hscalar
  have h1 : mvfderiv I (fun q => inner ℝ (A q) (W q)) p (X p) =
      inner ℝ (cov A p (X p)) (W p) + inner ℝ (A p) (D p) := by
    simpa only [D] using (TangentContorsion.tangentMetricCompatible_iff cov).mp hm
      (X := X) (σ := A) (τ := W) (x := p)
      ((hX p).mdifferentiableAt (by norm_num))
      ((hA p).mdifferentiableAt (by norm_num))
      ((hW p).mdifferentiableAt (by norm_num))
  have h2 : mvfderiv I (fun q => inner ℝ (Z q) (B q)) p (X p) =
      inner ℝ (C p) (B p) + inner ℝ (Z p) (cov B p (X p)) := by
    simpa only [C] using (TangentContorsion.tangentMetricCompatible_iff cov).mp hm
      (X := X) (σ := Z) (τ := B) (x := p)
      ((hX p).mdifferentiableAt (by norm_num))
      ((hZ p).mdifferentiableAt (by norm_num))
      ((hB p).mdifferentiableAt (by norm_num))
  have h3 : mvfderiv I (fun q => inner ℝ (C q) (W q)) p (Y p) =
      inner ℝ (cov C p (Y p)) (W p) + inner ℝ (C p) (B p) := by
    simpa only [B] using (TangentContorsion.tangentMetricCompatible_iff cov).mp hm
      (X := Y) (σ := C) (τ := W) (x := p)
      ((hY p).mdifferentiableAt (by norm_num))
      ((hC p).mdifferentiableAt (by norm_num))
      ((hW p).mdifferentiableAt (by norm_num))
  have h4 : mvfderiv I (fun q => inner ℝ (Z q) (D q)) p (Y p) =
      inner ℝ (A p) (D p) + inner ℝ (Z p) (cov D p (Y p)) := by
    simpa only [A] using (TangentContorsion.tangentMetricCompatible_iff cov).mp hm
      (X := Y) (σ := Z) (τ := D) (x := p)
      ((hY p).mdifferentiableAt (by norm_num))
      ((hZ p).mdifferentiableAt (by norm_num))
      ((hD p).mdifferentiableAt (by norm_num))
  simp only [add_apply] at hscalar
  rw [h1, h2, h3, h4] at hscalar
  change mvfderiv I s p (VectorField.mlieBracket I X Y p) =
    inner ℝ (cov Z p (VectorField.mlieBracket I X Y p)) (W p) +
      inner ℝ (Z p) (cov W p (VectorField.mlieBracket I X Y p)) at hbr
  change inner ℝ (cov A p (X p) - cov C p (Y p) -
      cov Z p (VectorField.mlieBracket I X Y p)) (W p) +
    inner ℝ (Z p) (cov B p (X p) - cov D p (Y p) -
      cov W p (VectorField.mlieBracket I X Y p)) = 0
  simp only [inner_sub_left, inner_sub_right]
  linear_combination hscalar + hbr

end SteklovLean.RiemannianCurvatureMetricSkew


