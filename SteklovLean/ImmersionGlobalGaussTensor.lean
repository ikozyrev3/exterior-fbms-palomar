module

public import SteklovLean.ImmersionAmbientFlatCommutator
public import SteklovLean.ImmersionGlobalNativeCurvatureRegularity

@[expose] public section

/-! The genuine Gauss curvature tensor equation on the complete original source.
This differentiates the exact immersed Gauss decomposition, applies the derived
Weingarten identity and ambient flatness, and therefore covers the compact core
and boundary as well as the regular ends. -/

noncomputable section
open Bundle Manifold
open scoped ContDiff Manifold
namespace SteklovLean.ImmersionGlobalGaussTensor
open ImmersionCoordinates ImmersionGaussFormula ImmersionLeviCivita
open ImmersionSmoothLeviRegularity ImmersionSecondFundamentalRegularity
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]

/-- The derivative of the exact Gauss decomposition, with all field regularity derived from the smooth immersion. -/
theorem differentiated_gauss_decomposition
    (F : C2Immersion (M := M) I)
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun)
    (Z Y : ∀ p : M, TangentSpace I p)
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Z))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y))
    (p : M) (X : TangentSpace I p) :
    mvfderiv I (fun q => ambientPushforwardDifferential F Z q (Y q)) p X =
      ambientPushforwardDifferential F
        (fun q => inducedLeviConnection F Z q (Y q)) p X +
      mvfderiv I (fun q => secondFundamentalForm F Z q (Y q)) p X := by
  let V : ∀ q : M, TangentSpace I q := fun q => inducedLeviConnection F Z q (Y q)
  let A : M → Ambient3 := fun q => ambientPushforwardDifferential F Z q (Y q)
  let N : M → Ambient3 := fun q => secondFundamentalForm F Z q (Y q)
  have hV : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% V) :=
    inducedLeviConnection_inner_contMDiff_one F hF Z Y hZ (hY.of_le (by norm_num))
  have hA : ContMDiff I 𝓘(ℝ, Ambient3) 1 A :=
    ambientPushforwardDifferential_contMDiff_one F hF Z Y hZ (hY.of_le (by norm_num))
  have hN : ContMDiff I 𝓘(ℝ, Ambient3) 1 N :=
    secondFundamentalForm_contMDiff_one F hF Z Y hZ hY
  have hPush : ContMDiff I 𝓘(ℝ, Ambient3) 1 (ambientPushforward F V) :=
    ambientPushforward_contMDiff_one F hF V hV
  have hEq : A = ambientPushforward F V + N := by
    funext q
    exact ImmersionExtrinsicConnection.ambientPushforwardDifferential_eq_inducedLevi_add_secondFundamentalForm
      F q Z ((hZ q).mdifferentiableAt (by norm_num)) (Y q)
  change mvfderiv I A p X = ambientPushforwardDifferential F V p X + mvfderiv I N p X
  rw [hEq, mvfderiv_add ((hPush p).mdifferentiableAt (by norm_num))
    ((hN p).mdifferentiableAt (by norm_num))]
  rfl

/-- Tangential pairing of the differentiated Gauss decomposition: the normal derivative contributes the Weingarten contraction. -/
theorem inner_differentiated_gauss
    (F : C2Immersion (M := M) I)
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun)
    (Z Y W X : ∀ p : M, TangentSpace I p)
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Z))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y))
    (hW : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% W))
    (p : M) :
    inner ℝ
      (mvfderiv I (fun q => ambientPushforwardDifferential F Z q (Y q)) p (X p))
      (ImmersionInducedMetric.ambientDifferential F p (W p)) =
      ImmersionPullbackMetric.pullbackInner F p
        (inducedLeviConnection F
          (fun q => inducedLeviConnection F Z q (Y q)) p (X p))
        (W p) -
      inner ℝ (secondFundamentalForm F Z p (Y p))
        (secondFundamentalForm F W p (X p)) := by
  let V : ∀ q : M, TangentSpace I q := fun q => inducedLeviConnection F Z q (Y q)
  have hV : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% V) :=
    inducedLeviConnection_inner_contMDiff_one F hF Z Y hZ (hY.of_le (by norm_num))
  have hd := differentiated_gauss_decomposition F hF Z Y hZ hY p (X p)
  have hg := ImmersionExtrinsicConnection.ambientPushforwardDifferential_eq_inducedLevi_add_secondFundamentalForm
    F p V ((hV p).mdifferentiableAt (by norm_num)) (X p)
  have hw := inner_secondFundamental_derivative_pushforward F hF Z Y W X
    hZ hY (hW.of_le (by norm_num)) p
  have hnormal : inner ℝ (secondFundamentalForm F V p (X p))
      (ImmersionInducedMetric.ambientDifferential F p (W p)) = 0 := by
    rw [real_inner_comm]
    exact inner_ambientDifferential_secondFundamentalForm_eq_zero F V p (X p) (W p)
  rw [hd, inner_add_left, hg, inner_add_left, hnormal, add_zero]
  rw [ImmersionPullbackMetric.pullbackInner_apply]
  linarith

/-- Full Gauss tensor equation for the actual induced-Levi Riemann commutator and the genuine second fundamental form, at every source point. -/
theorem native_gauss_tensor
    (F : C2Immersion (M := M) I)
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun)
    (Z X Y W : ∀ p : M, TangentSpace I p)
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Z))
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y))
    (hW : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% W))
    (p : M) :
    ImmersionPullbackMetric.pullbackInner F p
      (ImmersionGlobalNativeCurvatureRegularity.globalNativeRiemann F X Y Z p)
      (W p) =
      inner ℝ (secondFundamentalForm F Z p (Y p))
        (secondFundamentalForm F W p (X p)) -
      inner ℝ (secondFundamentalForm F Z p (X p))
        (secondFundamentalForm F W p (Y p)) := by
  let V : ∀ q : M, TangentSpace I q := fun q => inducedLeviConnection F Z q (Y q)
  let V' : ∀ q : M, TangentSpace I q := fun q => inducedLeviConnection F Z q (X q)
  have hfirst := inner_differentiated_gauss F hF Z Y W X hZ hY hW
    p
  have hsecond := inner_differentiated_gauss F hF Z X W Y hZ hX hW
    p
  have hflat := ImmersionAmbientFlatCommutator.ambientPushforward_commutator_eq_mlieBracket
    F hF Z X Y hZ (hX.of_le (by norm_num)) (hY.of_le (by norm_num)) p
  have hflatPair := congrArg
    (fun v : Ambient3 => inner ℝ v (ImmersionInducedMetric.ambientDifferential F p (W p)))
    hflat
  have hthird := ImmersionExtrinsicConnection.ambientPushforwardDifferential_eq_inducedLevi_add_secondFundamentalForm
    F p Z ((hZ p).mdifferentiableAt (by norm_num))
      (VectorField.mlieBracket I X Y p)
  have hthirdPair :
      inner ℝ (ambientPushforwardDifferential F Z p (VectorField.mlieBracket I X Y p))
        (ImmersionInducedMetric.ambientDifferential F p (W p)) =
      ImmersionPullbackMetric.pullbackInner F p
        (inducedLeviConnection F Z p (VectorField.mlieBracket I X Y p)) (W p) := by
    rw [hthird, inner_add_left]
    have hn : inner ℝ (secondFundamentalForm F Z p (VectorField.mlieBracket I X Y p))
        (ImmersionInducedMetric.ambientDifferential F p (W p)) = 0 := by
      rw [real_inner_comm]
      exact inner_ambientDifferential_secondFundamentalForm_eq_zero F Z p
        (VectorField.mlieBracket I X Y p) (W p)
    rw [hn, add_zero, ImmersionPullbackMetric.pullbackInner_apply]
  rw [inner_sub_left, hfirst, hsecond, hthirdPair] at hflatPair
  change ImmersionPullbackMetric.pullbackInner F p
    (inducedLeviConnection F V p (X p) -
      inducedLeviConnection F V' p (Y p) -
      inducedLeviConnection F Z p (VectorField.mlieBracket I X Y p))
      (W p) = _
  simp only [map_sub, sub_apply]
  linarith

end SteklovLean.ImmersionGlobalGaussTensor


