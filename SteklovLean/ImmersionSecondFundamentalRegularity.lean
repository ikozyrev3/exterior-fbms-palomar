module

public import SteklovLean.ImmersionNormalFieldDerivative
public import SteklovLean.ImmersionSmoothLeviRegularity

@[expose] public section

/-! C¹ regularity of the actual second fundamental form of a smooth immersion. -/

noncomputable section
set_option linter.unusedSectionVars false
open Bundle Manifold
open scoped ContDiff Manifold
namespace SteklovLean.ImmersionSecondFundamentalRegularity
open ImmersionCoordinates ImmersionInducedMetric ImmersionGaussFormula
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual ambient pushforward of a globally C² tangent field is C² for a smooth immersion. -/
theorem ambientPushforward_contMDiff_two (F : C2Immersion (M := M) I)
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun)
    (Y : ∀ p : M, TangentSpace I p)
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y)) :
    ContMDiff I 𝓘(ℝ, Ambient3) 2 (ambientPushforward F Y) := by
  have ht : ContMDiff I 𝓘(ℝ, Ambient3).tangent 2
      (fun p => tangentMap I 𝓘(ℝ, Ambient3) F.toFun (T% Y p)) := by
    exact (hF.contMDiff_tangentMap (m := 2) (by simp)).comp hY
  have hs : ContMDiff I 𝓘(ℝ, Ambient3) 2
      (fun p => (tangentMap I 𝓘(ℝ, Ambient3) F.toFun (T% Y p)).2) := by
    exact (contMDiff_snd_tangentBundle_modelSpace Ambient3 𝓘(ℝ, Ambient3)).comp ht
  have heq : ambientPushforward F Y =
      (fun p => (tangentMap I 𝓘(ℝ, Ambient3) F.toFun (T% Y p)).2) := by
    funext p
    rfl
  exact heq ▸ hs

/-- Differentiating the actual ambient pushforward of a C² field along a C¹ field gives a C¹ ambient map. -/
theorem ambientPushforwardDifferential_contMDiff_one (F : C2Immersion (M := M) I)
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun)
    (Y X : ∀ p : M, TangentSpace I p)
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y))
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% X)) :
    ContMDiff I 𝓘(ℝ, Ambient3) 1
      (fun p => ambientPushforwardDifferential F Y p (X p)) := by
  have hpush := ambientPushforward_contMDiff_two F hF Y hY
  have ht : ContMDiff I 𝓘(ℝ, Ambient3).tangent 1
      (fun p => tangentMap I 𝓘(ℝ, Ambient3) (ambientPushforward F Y) (T% X p)) := by
    exact (hpush.contMDiff_tangentMap (m := 1) (by norm_num)).comp hX
  have hs := (contMDiff_snd_tangentBundle_modelSpace Ambient3 𝓘(ℝ, Ambient3)
    (n := 1)).comp ht
  have heq : (fun p => ambientPushforwardDifferential F Y p (X p)) =
      (fun p => (tangentMap I 𝓘(ℝ, Ambient3) (ambientPushforward F Y) (T% X p)).2) := by
    funext p
    rfl
  exact heq ▸ hs

/-- The ambient pushforward preserves C¹ regularity of a tangent field. -/
theorem ambientPushforward_contMDiff_one (F : C2Immersion (M := M) I)
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun)
    (Y : ∀ p : M, TangentSpace I p)
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% Y)) :
    ContMDiff I 𝓘(ℝ, Ambient3) 1 (ambientPushforward F Y) := by
  have ht : ContMDiff I 𝓘(ℝ, Ambient3).tangent 1
      (fun p => tangentMap I 𝓘(ℝ, Ambient3) F.toFun (T% Y p)) := by
    exact (hF.contMDiff_tangentMap (m := 1) (by simp)).comp hY
  have hs : ContMDiff I 𝓘(ℝ, Ambient3) 1
      (fun p => (tangentMap I 𝓘(ℝ, Ambient3) F.toFun (T% Y p)).2) := by
    exact (contMDiff_snd_tangentBundle_modelSpace Ambient3 𝓘(ℝ, Ambient3)).comp ht
  have heq : ambientPushforward F Y =
      (fun p => (tangentMap I 𝓘(ℝ, Ambient3) F.toFun (T% Y p)).2) := by
    funext p
    rfl
  exact heq ▸ hs

/-- The genuine second fundamental form along globally C² fields is a C¹ ambient field on the entire original smooth immersion. -/
theorem secondFundamentalForm_contMDiff_one (F : C2Immersion (M := M) I)
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun)
    (Y X : ∀ p : M, TangentSpace I p)
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y))
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X)) :
    ContMDiff I 𝓘(ℝ, Ambient3) 1
      (fun p => secondFundamentalForm F Y p (X p)) := by
  have hL := ImmersionSmoothLeviRegularity.inducedLeviConnection_inner_contMDiff_one
    F hF Y X hY (hX.of_le (by norm_num))
  have hA := ambientPushforward_contMDiff_one F hF
    (fun p => ImmersionLeviCivita.inducedLeviConnection F Y p (X p))
    hL
  have hD := ambientPushforwardDifferential_contMDiff_one F hF Y X hY (hX.of_le (by norm_num))
  have heq : (fun p => secondFundamentalForm F Y p (X p)) =
      (fun p => ambientPushforwardDifferential F Y p (X p) -
        ambientPushforward F
          (fun q => ImmersionLeviCivita.inducedLeviConnection F Y q (X q)) p) := by
    funext p
    have hYdiff : MDifferentiableAt I I.tangent (T% Y) p :=
      (hY p).mdifferentiableAt (by norm_num)
    have hg := ImmersionExtrinsicConnection.ambientPushforwardDifferential_eq_inducedLevi_add_secondFundamentalForm
      F p Y hYdiff (X p)
    change ambientPushforwardDifferential F Y p (X p) =
      ambientPushforward F (fun q => ImmersionLeviCivita.inducedLeviConnection F Y q (X q)) p +
        secondFundamentalForm F Y p (X p) at hg
    exact (eq_sub_iff_add_eq).2 (by
      calc
        secondFundamentalForm F Y p (X p) +
          ambientPushforward F (fun q => ImmersionLeviCivita.inducedLeviConnection F Y q (X q)) p =
            ambientPushforward F (fun q => ImmersionLeviCivita.inducedLeviConnection F Y q (X q)) p +
              secondFundamentalForm F Y p (X p) := add_comm _ _
        _ = ambientPushforwardDifferential F Y p (X p) := hg.symm)
  rw [heq]
  exact hD.sub hA

/-- The Weingarten identity instantiated with a genuine second-fundamental
normal field. Smoothness of this field is derived above from the immersion,
rather than supplied as an extra hypothesis. -/
theorem inner_secondFundamental_derivative_pushforward
    (F : C2Immersion (M := M) I)
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun)
    (Z W Y X : ∀ p : M, TangentSpace I p)
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Z))
    (hW : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% W))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% Y))
    (p : M) :
    inner ℝ
      (mvfderiv I (fun q => secondFundamentalForm F Z q (W q)) p (X p))
      (ambientDifferential F p (Y p)) =
      - inner ℝ (secondFundamentalForm F Z p (W p))
          (secondFundamentalForm F Y p (X p)) := by
  have hN := secondFundamentalForm_contMDiff_one F hF Z W hZ hW
  exact ImmersionNormalFieldDerivative.inner_normalDerivative_pushforward
    F (fun q => secondFundamentalForm F Z q (W q))
    (fun q => secondFundamentalForm_mem_normal F Z q (W q))
    Y p ((hN p).mdifferentiableAt (by norm_num))
    ((hY p).mdifferentiableAt (by norm_num)) (X p)
end SteklovLean.ImmersionSecondFundamentalRegularity


