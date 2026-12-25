module

public import SteklovLean.ImmersionGlobalNativeCurvatureGerm
public import SteklovLean.ImmersionLocalSmoothGerm

@[expose] public section

/-!
# Intrinsic frame independence of the actual native sectional quotient

Global C2 representatives of local tangent-frame germs and their
coefficients allow the local GL2 invariance theorem to compare arbitrary
global C2 tangent frames at a point on the original surface.
-/

noncomputable section
open Bundle Manifold Filter Module
open scoped ContDiff Manifold Topology RealInnerProductSpace

namespace SteklovLean.ImmersionNativeFrameIndependence

open ImmersionCoordinates ImmersionLocalSmoothGerm
open ImmersionGlobalNativeCurvatureGerm
open ImmersionGlobalNativeCurvatureGL2
open ImmersionGlobalNativeSectionalQuotient

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]

set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

/-- The coefficients of two global C2 fields relative to a globalized
local tangent frame have global C2 representatives and give exact frame
relations near the base point. -/
theorem exists_global_transition_coefficients
    (p : M) (e : Basis (Fin 2) ℝ E)
    (X : Fin 2 → (∀ q : M, TangentSpace I q))
    (hXe : ∀ i, (trivializationAt E (TangentSpace I) p).localFrame e i =ᶠ[𝓝 p] X i)
    (U V : ∀ q : M, TangentSpace I q)
    (hU : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% U))
    (hV : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% V)) :
    ∃ a b c d : M → ℝ,
      ContMDiff I 𝓘(ℝ, ℝ) 2 a ∧ ContMDiff I 𝓘(ℝ, ℝ) 2 b ∧
      ContMDiff I 𝓘(ℝ, ℝ) 2 c ∧ ContMDiff I 𝓘(ℝ, ℝ) 2 d ∧
      U =ᶠ[𝓝 p] (a • X 0 + b • X 1) ∧
      V =ᶠ[𝓝 p] (c • X 0 + d • X 1) := by
  classical
  let t := trivializationAt E (TangentSpace I) p
  have hp : p ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) p
  obtain ⟨a, ha, hae⟩ := exists_global_localFrameCoeff_germ p e U hU 0
  obtain ⟨b, hb, hbe⟩ := exists_global_localFrameCoeff_germ p e U hU 1
  obtain ⟨c, hc, hce⟩ := exists_global_localFrameCoeff_germ p e V hV 0
  obtain ⟨d, hd, hde⟩ := exists_global_localFrameCoeff_germ p e V hV 1
  refine ⟨a, b, c, d, ha, hb, hc, hd, ?_, ?_⟩
  · have hexp : U =ᶠ[𝓝 p]
        (fun q => ∑ i : Fin 2, t.localFrameCoeff I e i q (U q) • t.localFrame e i q) :=
      t.eventually_eq_localFrame_sum_coeff_smul e hp
    filter_upwards [hexp, hae, hbe, hXe 0, hXe 1] with q hq haq hbq hX0q hX1q
    change U q = a q • X 0 q + b q • X 1 q
    calc
      U q = ∑ i : Fin 2, t.localFrameCoeff I e i q (U q) •
          t.localFrame e i q := hq
      _ = t.localFrameCoeff I e 0 q (U q) • t.localFrame e 0 q +
          t.localFrameCoeff I e 1 q (U q) • t.localFrame e 1 q :=
        Fin.sum_univ_two _
      _ = a q • X 0 q + b q • X 1 q := by
        rw [haq, hbq, hX0q, hX1q]

  · have hexp : V =ᶠ[𝓝 p]
        (fun q => ∑ i : Fin 2, t.localFrameCoeff I e i q (V q) • t.localFrame e i q) :=
      t.eventually_eq_localFrame_sum_coeff_smul e hp
    filter_upwards [hexp, hce, hde, hXe 0, hXe 1] with q hq hcq hdq hX0q hX1q
    change V q = c q • X 0 q + d q • X 1 q
    calc
      V q = ∑ i : Fin 2, t.localFrameCoeff I e i q (V q) •
          t.localFrame e i q := hq
      _ = t.localFrameCoeff I e 0 q (V q) • t.localFrame e 0 q +
          t.localFrameCoeff I e 1 q (V q) • t.localFrame e 1 q :=
        Fin.sum_univ_two _
      _ = c q • X 0 q + d q • X 1 q := by
        rw [hcq, hdq, hX0q, hX1q]


/-! A linearly independent pair has an invertible transition matrix
relative to the globalized local frame. -/
theorem nativeSectionalQuotient_eq_globalizedFrame
    (F : C2Immersion (M := M) I)
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun)
    (p : M) (e : Basis (Fin 2) ℝ E)
    (X : Fin 2 → (∀ q : M, TangentSpace I q))
    (hX : ∀ i, ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% (X i)))
    (hXe : ∀ i, (trivializationAt E (TangentSpace I) p).localFrame e i =ᶠ[𝓝 p] X i)
    (U V : ∀ q : M, TangentSpace I q)
    (hU : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% U))
    (hV : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% V))
    (hli : LinearIndependent ℝ ![U p, V p]) :
    nativeSectionalQuotient F U V p =
      nativeSectionalQuotient F (X 0) (X 1) p := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hUe, hVe⟩ :=
    exists_global_transition_coefficients p e X hXe U V hU hV
  have hdet : a p * d p - b p * c p ≠ 0 := by
    intro hzero
    have hpositive := nativeGramDet_pos_of_linearIndependent F U V p hli
    have hgram := nativeGramDet_congr_of_eventuallyEq F U
      (a • X 0 + b • X 1) V (c • X 0 + d • X 1) p hUe hVe
    rw [hgram, nativeGramDet_linearCombination F a b c d (X 0) (X 1) p,
      hzero] at hpositive
    norm_num at hpositive
  exact nativeSectionalQuotient_localGL2 F hF a b c d ha hb hc hd
    (X 0) (X 1) U V (hX 0) (hX 1) hU hV p hUe hVe hdet

/-- The actual induced-Levi sectional curvature scalar is independent of
the choice of globally C2 tangent frame at any point of a two-dimensional
smooth source. The comparison frame is constructed from the tangent-bundle
trivialization at that point. -/
theorem nativeSectionalQuotient_frame_independent
    (F : C2Immersion (M := M) I)
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun)
    (p : M) (e : Basis (Fin 2) ℝ E)
    (U V U' V' : ∀ q : M, TangentSpace I q)
    (hU : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% U))
    (hV : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% V))
    (hU' : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% U'))
    (hV' : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% V'))
    (hli : LinearIndependent ℝ ![U p, V p])
    (hli' : LinearIndependent ℝ ![U' p, V' p]) :
    nativeSectionalQuotient F U V p = nativeSectionalQuotient F U' V' p := by
  obtain ⟨X, hX, hXe, _⟩ := exists_global_tangent_frame_at (I := I) p e
  calc
    nativeSectionalQuotient F U V p =
        nativeSectionalQuotient F (X 0) (X 1) p :=
      nativeSectionalQuotient_eq_globalizedFrame F hF p e X hX hXe U V hU hV hli
    _ = nativeSectionalQuotient F U' V' p :=
      (nativeSectionalQuotient_eq_globalizedFrame F hF p e X hX hXe
        U' V' hU' hV' hli').symm

end SteklovLean.ImmersionNativeFrameIndependence


