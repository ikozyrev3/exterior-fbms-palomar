module

public import SteklovLean.RiemannianLeviRegularity

@[expose] public section

/-! Actual intrinsic Riemann curvature and its continuity for a smooth metric. -/
noncomputable section
set_option autoImplicit false
open Bundle Manifold
open scoped ContDiff Manifold
namespace SteklovLean.RiemannianCurvature
open RiemannianLeviCivita RiemannianLeviRegularity
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 2 E (fun p : M ↦ TangentSpace I p)]

/-- The Riemann commutator of the actual chosen intrinsic Levi--Civita connection,
with the same sign convention as the existing immersion curvature. -/
def riemann
    (X Y Z : ∀ p : M, TangentSpace I p) (p : M) : TangentSpace I p :=
  connection I
      (fun q => connection I Z q (Y q)) p (X p) -
    connection I
      (fun q => connection I Z q (X q)) p (Y p) -
    connection I Z p (VectorField.mlieBracket I X Y p)

set_option maxHeartbeats 800000 in
set_option linter.style.haveILetI false in
/-- The intrinsic Riemann commutator is continuous on C² tangent fields
for a C² metric, without any immersion or end-model assumption. -/
theorem riemann_continuous
    (X Y Z : ∀ p : M, TangentSpace I p)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y))
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Z)) :
    Continuous (fun p : M => (⟨p, riemann I X Y Z p⟩ : TangentBundle I M)) := by
  let cov := connection (M := M) I
  have outer (U V : ∀ p : M, TangentSpace I p)
      (hU : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% U))
      (hV : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% V)) :
      ContMDiff I (I.prod 𝓘(ℝ, E)) 0
        (T% fun p => cov U p (V p)) := by
    have haction : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 0
        (fun p => (TotalSpace.mk' (E →L[ℝ] E) p (cov U p) :
          TotalSpace (E →L[ℝ] E)
            (fun q => TangentSpace I q →L[ℝ] TangentSpace I q))) := by
      have hU' : ContMDiff I (I.prod 𝓘(ℝ, E)) (0 + 1) (T% U) := by
        convert hU using 1; norm_num
      rw [← contMDiffOn_univ]
      exact (connection_contMDiff_zero I).contMDiff.contMDiff (by
        simpa only [contMDiffOn_univ] using hU')
    exact haction.clm_bundle_apply (hV.of_le (by norm_num))
  have hYZ : ContMDiff I (I.prod 𝓘(ℝ, E)) 1
      (T% fun p => cov Z p (Y p)) :=
    connection_inner_contMDiff_one I Z Y hZ
      (hY.of_le (by norm_num))
  have hXZ : ContMDiff I (I.prod 𝓘(ℝ, E)) 1
      (T% fun p => cov Z p (X p)) :=
    connection_inner_contMDiff_one I Z X hZ
      (hX.of_le (by norm_num))
  have hfirst := outer (fun p => cov Z p (Y p)) X hYZ
    (hX.of_le (by norm_num))
  have hsecond := outer (fun p => cov Z p (X p)) Y hXZ
    (hY.of_le (by norm_num))
  have hbracket : ContMDiff I (I.prod 𝓘(ℝ, E)) 1
      (T% (VectorField.mlieBracket I X Y)) := by
    letI : IsManifold I (2 + 1) M := by norm_num; infer_instance
    letI : IsManifold I (minSmoothness ℝ 2) M := by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
    intro p
    exact (hX p).mlieBracket_vectorField (hY p) (by norm_num)
  have hthird : ContMDiff I (I.prod 𝓘(ℝ, E)) 1
      (T% fun p => cov Z p (VectorField.mlieBracket I X Y p)) :=
    connection_inner_contMDiff_one I Z
      (VectorField.mlieBracket I X Y) hZ hbracket
  have hcurv : ContMDiff I (I.prod 𝓘(ℝ, E)) 0
      (T% fun p => riemann I X Y Z p) := by
    convert (hfirst.sub_section hsecond).sub_section
      (hthird.of_le (by norm_num)) using 1
    funext p
    rfl
  exact hcurv.continuous

end SteklovLean.RiemannianCurvature


