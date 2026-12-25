module

public import SteklovLean.ImmersionScalarLieBracket
public import SteklovLean.ImmersionSecondFundamentalRegularity

@[expose] public section

/-! Ambient flatness for genuine vector fields along a smooth immersion.
The vector-valued commutator is proved coordinatewise from the already formalized
scalar manifold Lie-bracket identity; no flatness equation is taken as an axiom. -/

noncomputable section
set_option linter.unusedSectionVars false
open Bundle Manifold VectorField
open scoped ContDiff Manifold
namespace SteklovLean.ImmersionAmbientFlatCommutator
open ImmersionCoordinates
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]

/-- A Euclidean coordinate projection commutes with the actual manifold differential. -/
theorem mvfderiv_proj (U : M → Ambient3)
    (hU : ContMDiff I 𝓘(ℝ, Ambient3) 1 U) (i : Fin 3)
    (p : M) (X : TangentSpace I p) :
    mvfderiv I (fun q => ambientCoordinate i (U q)) p X =
      ambientCoordinate i (mvfderiv I U p X) := by
  have hproj : MDifferentiableAt 𝓘(ℝ, Ambient3) 𝓘(ℝ, ℝ)
      (ambientCoordinate i : Ambient3 → ℝ) (U p) :=
    (ambientCoordinate i).differentiableAt.mdifferentiableAt
  have hUp : MDifferentiableAt I 𝓘(ℝ, Ambient3) U p :=
    (hU p).mdifferentiableAt (by norm_num)
  have hc := mfderiv_comp p hproj hUp
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at hc
  change mvfderiv I (fun q => ambientCoordinate i (U q)) p X = _
  exact congrArg (fun L : TangentSpace I p →L[ℝ] ℝ => L X) hc

/-- A directional derivative of a C² ambient field along a C¹ tangent field is C¹. -/
theorem directional_contMDiff_one (U : M → Ambient3)
    (hU : ContMDiff I 𝓘(ℝ, Ambient3) 2 U)
    (Y : ∀ p : M, TangentSpace I p)
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% Y)) :
    ContMDiff I 𝓘(ℝ, Ambient3) 1
      (fun p => mvfderiv I U p (Y p)) := by
  have ht : ContMDiff I 𝓘(ℝ, Ambient3).tangent 1
      (fun p => tangentMap I 𝓘(ℝ, Ambient3) U (T% Y p)) := by
    exact (hU.contMDiff_tangentMap (m := 1) (by norm_num)).comp hY
  have hs := (contMDiff_snd_tangentBundle_modelSpace Ambient3 𝓘(ℝ, Ambient3)
    (n := 1)).comp ht
  have heq : (fun p => mvfderiv I U p (Y p)) =
      (fun p => (tangentMap I 𝓘(ℝ, Ambient3) U (T% Y p)).2) := by
    funext p
    rfl
  exact heq ▸ hs

/-- The ambient vector-valued derivative commutator is the derivative along the genuine Lie bracket. -/
theorem ambient_commutator_eq_mlieBracket
    (F : C2Immersion (M := M) I)
    (U : M → Ambient3)
    (hU : ContMDiff I 𝓘(ℝ, Ambient3) 2 U)
    (X Y : ∀ p : M, TangentSpace I p)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% Y))
    (p : M) :
    mvfderiv I (fun q => mvfderiv I U q (Y q)) p (X p) -
      mvfderiv I (fun q => mvfderiv I U q (X q)) p (Y p) =
        mvfderiv I U p (VectorField.mlieBracket I X Y p) := by
  ext i
  let f : M → ℝ := fun q => ambientCoordinate i (U q)
  have hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f :=
    (ambientCoordinate i).contMDiff.comp hU
  have hVY := directional_contMDiff_one U hU Y hY
  have hVX := directional_contMDiff_one U hU X hX
  have hscalar := ImmersionScalarLieBracket.scalar_commutator_eq_mlieBracket
    F hf X Y p ((hX p).mdifferentiableAt (by norm_num))
      ((hY p).mdifferentiableAt (by norm_num))
  have hfeqY : (fun q => mvfderiv I f q (Y q)) =
      (fun q => ambientCoordinate i (mvfderiv I U q (Y q))) := by
    funext q
    exact mvfderiv_proj U (hU.of_le (by norm_num)) i q (Y q)
  have hfeqX : (fun q => mvfderiv I f q (X q)) =
      (fun q => ambientCoordinate i (mvfderiv I U q (X q))) := by
    funext q
    exact mvfderiv_proj U (hU.of_le (by norm_num)) i q (X q)
  rw [hfeqY, hfeqX] at hscalar
  rw [mvfderiv_proj _ hVY i p (X p),
    mvfderiv_proj _ hVX i p (Y p),
    mvfderiv_proj U (hU.of_le (by norm_num)) i p
      (VectorField.mlieBracket I X Y p)] at hscalar
  rw [← map_sub] at hscalar
  simpa only [ambientCoordinate_apply] using hscalar

/-- Ambient flatness instantiated with the actual immersed tangent pushforward. -/
theorem ambientPushforward_commutator_eq_mlieBracket
    (F : C2Immersion (M := M) I)
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun)
    (Z X Y : ∀ p : M, TangentSpace I p)
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Z))
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% Y))
    (p : M) :
    mvfderiv I (fun q => ImmersionGaussFormula.ambientPushforwardDifferential F Z q (Y q)) p (X p) -
      mvfderiv I (fun q => ImmersionGaussFormula.ambientPushforwardDifferential F Z q (X q)) p (Y p) =
        ImmersionGaussFormula.ambientPushforwardDifferential F Z p
          (VectorField.mlieBracket I X Y p) := by
  exact ambient_commutator_eq_mlieBracket F
    (ImmersionGaussFormula.ambientPushforward F Z)
    (ImmersionSecondFundamentalRegularity.ambientPushforward_contMDiff_two F hF Z hZ)
    X Y hX hY p

end SteklovLean.ImmersionAmbientFlatCommutator


