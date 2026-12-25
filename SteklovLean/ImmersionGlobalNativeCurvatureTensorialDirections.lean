module

public import SteklovLean.ImmersionGlobalNativeCurvatureRegularity
public import SteklovLean.ImmersionSmoothLeviRegularity

@[expose] public section

/-!
# First tensorial slot of the original intrinsic curvature commutator

The global induced-Levi curvature commutator is linear over smooth scalar
functions in its first tangent argument.  This is the first local-frame
independence identity needed for a global intrinsic Gaussian scalar.
-/

noncomputable section
open Bundle Manifold VectorField
open scoped ContDiff Manifold

namespace SteklovLean.ImmersionGlobalNativeCurvatureTensorialDirections

open ImmersionCoordinates ImmersionLeviCivita
open ImmersionSmoothLeviRegularity
open ImmersionGlobalNativeCurvatureRegularity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]

set_option maxHeartbeats 800000 in
/-- The native induced-Levi Riemann commutator is pointwise linear over a
smooth scalar multiplier in its first direction. -/
theorem globalNativeRiemann_smul_first
    (F : C2Immersion (M := M) I)
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    (X Y Z : ∀ p : M, TangentSpace I p)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X))
    (_hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y))
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Z))
    (p : M) :
    globalNativeRiemann F (f • X) Y Z p =
      f p • globalNativeRiemann F X Y Z p := by
  let cov := inducedLeviConnection F
  let U : ∀ q : M, TangentSpace I q := fun q => cov Z q (X q)
  have hU : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% U) :=
    inducedLeviConnection_inner_contMDiff_one F hF Z X hZ
      (hX.of_le (by norm_num))
  have hUd : MDiffAt (T% U) p := (hU p).mdifferentiableAt (by norm_num)
  have hfd : MDiffAt f p := (hf p).mdifferentiableAt (by norm_num)
  have hXd : MDiffAt (T% X) p := (hX p).mdifferentiableAt (by norm_num)
  have hfield : (fun q => cov Z q ((f • X) q)) = f • U := by
    funext q
    simp [U, map_smul]
  have hleib := cov.isCovariantDerivativeOn.leibniz hUd hfd
  have hleibY := congrArg (fun L : TangentSpace I p →L[ℝ] TangentSpace I p => L (Y p)) hleib
  have hbracket := VectorField.mlieBracket_smul_left (I := I) (V := X) (W := Y)
    hfd hXd
  unfold globalNativeRiemann
  change cov (fun q => cov Z q (Y q)) p ((f • X) p) -
      cov (fun q => cov Z q ((f • X) q)) p (Y p) -
      cov Z p (VectorField.mlieBracket I (f • X) Y p) = _
  rw [hfield, hbracket]
  simp only [map_smul, map_add] at *
  rw [hleibY]
  simp only [ContinuousLinearMap.smulRight_apply, add_apply, smul_apply] at *
  change cov (fun q => cov Z q (Y q)) p (f p • X p) -
      (f p • cov U p (Y p) + (d% f p) (Y p) • U p) -
      (-(d% f p) (Y p) • cov Z p (X p) +
        f p • cov Z p (VectorField.mlieBracket I X Y p)) =
    f p • (cov (fun q => cov Z q (Y q)) p (X p) -
      cov U p (Y p) - cov Z p (VectorField.mlieBracket I X Y p))
  rw [map_smul]
  dsimp only [U]
  module

/-- The chosen Riemann commutator is antisymmetric in its first two
directions, with no regularity assumptions needed for this algebraic fact. -/
theorem globalNativeRiemann_swap
    (F : C2Immersion (M := M) I)
    (X Y Z : ∀ p : M, TangentSpace I p) (p : M) :
    globalNativeRiemann F X Y Z p =
      -globalNativeRiemann F Y X Z p := by
  have hb : VectorField.mlieBracket I Y X p =
      -VectorField.mlieBracket I X Y p :=
    VectorField.mlieBracket_swap_apply
  unfold globalNativeRiemann
  rw [hb, map_neg]
  module

/-- Consequently the commutator is also pointwise linear over smooth
scalars in its second tangent direction. -/
theorem globalNativeRiemann_smul_second
    (F : C2Immersion (M := M) I)
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    (X Y Z : ∀ p : M, TangentSpace I p)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y))
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Z))
    (p : M) :
    globalNativeRiemann F X (f • Y) Z p =
      f p • globalNativeRiemann F X Y Z p := by
  calc
    globalNativeRiemann F X (f • Y) Z p =
        -globalNativeRiemann F (f • Y) X Z p :=
      globalNativeRiemann_swap F X (f • Y) Z p
    _ = -(f p • globalNativeRiemann F Y X Z p) := by
      rw [globalNativeRiemann_smul_first F hF f hf Y X Z hY hX hZ p]
    _ = f p • globalNativeRiemann F X Y Z p := by
      rw [globalNativeRiemann_swap F Y X Z p]
      module

end SteklovLean.ImmersionGlobalNativeCurvatureTensorialDirections


