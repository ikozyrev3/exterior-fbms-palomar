module

public import SteklovLean.ImmersionGlobalNativeCurvatureTensorialDirections

@[expose] public section

/-!
# Additivity of the global induced-Levi curvature commutator

These identities complement the proved scalar linearity in the first two
tangent directions. They use the actual connection additivity and the
Mathlib Lie-bracket addition rules, without substituting a graph model for
the original surface.
-/

noncomputable section
open Bundle Manifold VectorField
open scoped ContDiff Manifold

namespace SteklovLean.ImmersionGlobalNativeCurvatureAdditivity

open ImmersionCoordinates ImmersionLeviCivita
open ImmersionSmoothLeviRegularity
open ImmersionGlobalNativeCurvatureRegularity
open ImmersionGlobalNativeCurvatureTensorialDirections

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]

set_option maxHeartbeats 800000 in
/-- Pointwise additivity of the actual Riemann commutator in its first
tangent direction. -/
theorem globalNativeRiemann_add_first
    (F : C2Immersion (M := M) I)
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun)
    (X X' Y Z : ∀ p : M, TangentSpace I p)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X))
    (hX' : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X'))
    (_hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y))
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Z))
    (p : M) :
    globalNativeRiemann F (X + X') Y Z p =
      globalNativeRiemann F X Y Z p +
        globalNativeRiemann F X' Y Z p := by
  let cov := inducedLeviConnection F
  let U : ∀ q : M, TangentSpace I q := fun q => cov Z q (X q)
  let U' : ∀ q : M, TangentSpace I q := fun q => cov Z q (X' q)
  have hU : MDiffAt (T% U) p :=
    ((inducedLeviConnection_inner_contMDiff_one F hF Z X hZ
      (hX.of_le (by norm_num))) p).mdifferentiableAt (by norm_num)
  have hU' : MDiffAt (T% U') p :=
    ((inducedLeviConnection_inner_contMDiff_one F hF Z X' hZ
      (hX'.of_le (by norm_num))) p).mdifferentiableAt (by norm_num)
  have hfield : (fun q => cov Z q ((X + X') q)) = U + U' := by
    funext q
    simp [U, U', map_add]
  have hcovAdd := cov.isCovariantDerivativeOn.add hU hU'
  have hbracket := VectorField.mlieBracket_add_left
    ((hX p).mdifferentiableAt (by norm_num))
    ((hX' p).mdifferentiableAt (by norm_num)) (W := Y)
  unfold globalNativeRiemann
  change cov (fun q => cov Z q (Y q)) p ((X + X') p) -
      cov (fun q => cov Z q ((X + X') q)) p (Y p) -
      cov Z p (VectorField.mlieBracket I (X + X') Y p) = _
  rw [hfield, hbracket, hcovAdd]
  change cov (fun q => cov Z q (Y q)) p (X p + X' p) -
      (cov U p (Y p) + cov U' p (Y p)) -
      cov Z p (VectorField.mlieBracket I X Y p +
        VectorField.mlieBracket I X' Y p) =
    (cov (fun q => cov Z q (Y q)) p (X p) - cov U p (Y p) -
      cov Z p (VectorField.mlieBracket I X Y p)) +
    (cov (fun q => cov Z q (Y q)) p (X' p) - cov U' p (Y p) -
      cov Z p (VectorField.mlieBracket I X' Y p))
  rw [map_add, map_add]
  module

/-- Pointwise additivity in the second tangent direction follows from
antisymmetry and first-direction additivity. -/
theorem globalNativeRiemann_add_second
    (F : C2Immersion (M := M) I)
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun)
    (X Y Y' Z : ∀ p : M, TangentSpace I p)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y))
    (hY' : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y'))
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Z))
    (p : M) :
    globalNativeRiemann F X (Y + Y') Z p =
      globalNativeRiemann F X Y Z p +
        globalNativeRiemann F X Y' Z p := by
  calc
    globalNativeRiemann F X (Y + Y') Z p =
        -globalNativeRiemann F (Y + Y') X Z p :=
      globalNativeRiemann_swap F X (Y + Y') Z p
    _ = -(globalNativeRiemann F Y X Z p +
          globalNativeRiemann F Y' X Z p) := by
      rw [globalNativeRiemann_add_first F hF Y Y' X Z hY hY' hX hZ p]
    _ = globalNativeRiemann F X Y Z p +
          globalNativeRiemann F X Y' Z p := by
      rw [globalNativeRiemann_swap F Y X Z p,
        globalNativeRiemann_swap F Y' X Z p]
      module

/-- Pointwise additivity in the third tangent field follows from actual
connection additivity at both levels of the Riemann commutator. -/
theorem globalNativeRiemann_add_third
    (F : C2Immersion (M := M) I)
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun)
    (X Y Z Z' : ∀ p : M, TangentSpace I p)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y))
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Z))
    (hZ' : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Z'))
    (p : M) :
    globalNativeRiemann F X Y (Z + Z') p =
      globalNativeRiemann F X Y Z p +
        globalNativeRiemann F X Y Z' p := by
  let cov := inducedLeviConnection F
  let U : ∀ q : M, TangentSpace I q := fun q => cov Z q (Y q)
  let U' : ∀ q : M, TangentSpace I q := fun q => cov Z' q (Y q)
  let V : ∀ q : M, TangentSpace I q := fun q => cov Z q (X q)
  let V' : ∀ q : M, TangentSpace I q := fun q => cov Z' q (X q)
  have hU : MDiffAt (T% U) p :=
    ((inducedLeviConnection_inner_contMDiff_one F hF Z Y hZ
      (hY.of_le (by norm_num))) p).mdifferentiableAt (by norm_num)
  have hU' : MDiffAt (T% U') p :=
    ((inducedLeviConnection_inner_contMDiff_one F hF Z' Y hZ'
      (hY.of_le (by norm_num))) p).mdifferentiableAt (by norm_num)
  have hV : MDiffAt (T% V) p :=
    ((inducedLeviConnection_inner_contMDiff_one F hF Z X hZ
      (hX.of_le (by norm_num))) p).mdifferentiableAt (by norm_num)
  have hV' : MDiffAt (T% V') p :=
    ((inducedLeviConnection_inner_contMDiff_one F hF Z' X hZ'
      (hX.of_le (by norm_num))) p).mdifferentiableAt (by norm_num)
  have hfield (W : ∀ q : M, TangentSpace I q) :
      (fun q => cov (Z + Z') q (W q)) =
        (fun q => cov Z q (W q)) + (fun q => cov Z' q (W q)) := by
    funext q
    have hadd := cov.isCovariantDerivativeOn.add
      ((hZ q).mdifferentiableAt (by norm_num))
      ((hZ' q).mdifferentiableAt (by norm_num))
    simpa only [Pi.add_apply, add_apply] using
      congrArg (fun L : TangentSpace I q →L[ℝ] TangentSpace I q => L (W q)) hadd
  have hcovU := cov.isCovariantDerivativeOn.add hU hU'
  have hcovV := cov.isCovariantDerivativeOn.add hV hV'
  have hcovZ := cov.isCovariantDerivativeOn.add
    ((hZ p).mdifferentiableAt (by norm_num))
    ((hZ' p).mdifferentiableAt (by norm_num))
  unfold globalNativeRiemann
  change cov (fun q => cov (Z + Z') q (Y q)) p (X p) -
      cov (fun q => cov (Z + Z') q (X q)) p (Y p) -
      cov (Z + Z') p (VectorField.mlieBracket I X Y p) = _
  rw [hfield Y, hfield X, hcovU, hcovV, hcovZ]
  change (cov U p (X p) + cov U' p (X p)) -
      (cov V p (Y p) + cov V' p (Y p)) -
      (cov Z p (VectorField.mlieBracket I X Y p) +
        cov Z' p (VectorField.mlieBracket I X Y p)) =
    (cov U p (X p) - cov V p (Y p) -
      cov Z p (VectorField.mlieBracket I X Y p)) +
    (cov U' p (X p) - cov V' p (Y p) -
      cov Z' p (VectorField.mlieBracket I X Y p))
  module

end SteklovLean.ImmersionGlobalNativeCurvatureAdditivity


