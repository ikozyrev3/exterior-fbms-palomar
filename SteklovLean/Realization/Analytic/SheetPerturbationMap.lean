module

public import SteklovLean.Realization.Analytic.SheetOperatorRelation
public import SteklovLean.Realization.Analytic.StackingSheetMarks

@[expose] public section

/-! **prop:operator, the perturbation on one sheet as a bounded linear map.** The source `𝔯² (J_C - J_{Y'}) u` is determined by the height `u` (`source_eq_zero`) and depends linearly on it; so the
estimate of the source is an estimate of an operator norm between the height space and the source space of the sheet (`exists_perturbation_map`). `stacking_perturbation_map`: for the sheets of the
constructed stacking its norm is at most `A Y^N √τ |log τ|²`. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Jets Metric Collar Interface SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.StackOuter
open SteklovLean.Realization.Finite.BridgeScale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local instance localInstance_03d85fbb_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem partialD_combination {u v : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (k : ℝ) (w : ℝ × ℝ) (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    partialD w (fun q => k * u q + v q) p = k * partialD w u p + partialD w v p := by
  change fderiv ℝ (fun q => k * u q + v q) p w = k * fderiv ℝ u p w + fderiv ℝ v p w
  have h : HasFDerivAt (fun q => k * u q + v q) (k • fderiv ℝ u p + fderiv ℝ v p) p := (hu.hasFDerivAt.const_mul k).add hv.hasFDerivAt
  rw [h.fderiv]
  rfl

theorem smoothJet_combination {u v : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (k : ℝ) (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) (i : Fin 6) :
    smoothJet (fun q => k * u q + v q) i p = k * smoothJet u i p + smoothJet v i p := by
  have d {g : ℝ × ℝ → ℝ} (h : ContDiffAt ℝ 2 g p) : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ g q :=
    (h.eventually (by simp)).mono fun q hq => hq.differentiableAt (by norm_num)
  have d2 {g : ℝ × ℝ → ℝ} (h : ContDiffAt ℝ 2 g p) (w : ℝ × ℝ) : DifferentiableAt ℝ (partialD w g) p :=
    ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply (differentiableAt_const w)
  have e (w) : partialD w (fun q => k * u q + v q) =ᶠ[𝓝 p] fun q => k * partialD w u q + partialD w v q := by
    filter_upwards [d hu, d hv] with q h1 h2 using partialD_combination k w h1 h2
  have e2 (w w') : partialD w (partialD w' fun q => k * u q + v q) p = k * partialD w (partialD w' u) p + partialD w (partialD w' v) p := by
    refine Eq.trans ?_ (partialD_combination k w (d2 hu w') (d2 hv w'))
    change fderiv ℝ _ p w = fderiv ℝ _ p w
    rw [(e w').fderiv_eq]
  fin_cases i
  · rfl
  · exact (e _).self_of_nhds
  · exact (e _).self_of_nhds
  · exact e2 _ _
  · exact e2 _ _
  · exact e2 _ _

/-- The operator of a chart is linear. -/
theorem chartJacobi_combination (Y : ℝ × ℝ → ExteriorAmbient) {u v : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (k : ℝ) (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    chartJacobi Y (fun q => k * u q + v q) p = k * chartJacobi Y u p + chartJacobi Y v p := by
  unfold chartJacobi
  simp only [conjJacobi_eq, smoothJet_combination k hu hv, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

namespace SheetOperatorData

/-- `L` is the perturbation `u ↦ 𝔯² (J_C - J_{Y'}) u` on the sheet. -/
def IsPerturbation (O : SheetOperatorData) (Y' : ℝ × ℝ → ExteriorAmbient) (L : O.Space →L[ℝ] O.src.Space) : Prop :=
  ∀ u p, filledDoublingA O.T.d < p.1 → O.T.outside O.R p → O.src.toFun (L u) (sheetJetPoint (filledDoublingA O.T.d) p) =
    O.𝔯 (sheetJetPoint (filledDoublingA O.T.d) p) ^ 2 * (filledDoublingNativeGlobalConjugatedJacobi O.T.pole.le O.T.le_half (O.toFun u) p - chartJacobi Y' (O.toFun u) p)

variable {O : SheetOperatorData} {C Λ0 K r1 Kκ : ℝ}

theorem source_ext (h : O.Admissible C Λ0 K r1 Kκ) {q q' : O.src.Space}
    (hq : ∀ p, filledDoublingA O.T.d < p.1 → O.T.outside O.R p → O.src.toFun q (sheetJetPoint (filledDoublingA O.T.d) p) = O.src.toFun q' (sheetJetPoint (filledDoublingA O.T.d) p)) : q = q' :=
  sub_eq_zero.mp (source_eq_zero h fun p h1 h2 => by rw [map_sub, Pi.sub_apply, hq p h1 h2, sub_self])

/-- The perturbation is unique. -/
theorem IsPerturbation.unique (h : O.Admissible C Λ0 K r1 Kκ) {Y' : ℝ × ℝ → ExteriorAmbient} {L L' : O.Space →L[ℝ] O.src.Space} (hL : O.IsPerturbation Y' L) (hL' : O.IsPerturbation Y' L') :
    L = L' := ContinuousLinearMap.ext fun u => source_ext h fun p h1 h2 => (hL u p h1 h2).trans (hL' u p h1 h2).symm

/-- **An estimate of the source for every height gives a bounded linear map with the same constant.** -/
theorem exists_perturbation_of_sources (h : O.Admissible C Λ0 K r1 Kκ) {Y' : ℝ × ℝ → ExteriorAmbient} {b : ℝ} (hb : 0 ≤ b)
    (ex : ∀ (u : O.Space) (M : ℝ), 0 ≤ M → O.Bound (O.toFun u) M → ∃ q : O.src.Space, ‖q‖ ≤ b * M ∧ ∀ p, filledDoublingA O.T.d < p.1 → O.T.outside O.R p →
      O.src.toFun q (sheetJetPoint (filledDoublingA O.T.d) p) = O.𝔯 (sheetJetPoint (filledDoublingA O.T.d) p) ^ 2 *
        (filledDoublingNativeGlobalConjugatedJacobi O.T.pole.le O.T.le_half (O.toFun u) p - chartJacobi Y' (O.toFun u) p)) :
    ∃ L : O.Space →L[ℝ] O.src.Space, ‖L‖ ≤ b ∧ O.IsPerturbation Y' L := by
  have bd (u : O.Space) {M : ℝ} (hM : ‖u‖ < M) := ex u M ((norm_nonneg u).trans hM.le) (O.bound_of_lt hM)
  choose Q hQ1 hQ2 using fun u : O.Space => bd u (lt_add_one ‖u‖)
  have lin (k : ℝ) (u v : O.Space) : Q (k • u + v) = k • Q u + Q v := by
    refine source_ext h fun p h1 h2 => ?_
    have e : O.toFun (k • u + v) = fun p => k * O.toFun u p + O.toFun v p := by rw [map_add, map_smul]; rfl
    have cu := ((O.isHeight u).regular p h2).interior h1
    have cv := ((O.isHeight v).regular p h2).interior h1
    have e' : O.src.toFun (k • Q u + Q v) = fun p => k * O.src.toFun (Q u) p + O.src.toFun (Q v) p := by rw [map_add, map_smul]; rfl
    rw [hQ2 _ p h1 h2, e']
    beta_reduce
    rw [hQ2 u p h1 h2, hQ2 v p h1 h2, e, jacobi_combination _ _ k p cu cv, chartJacobi_combination Y' k cu cv]
    ring
  have zero : Q 0 = 0 := by simpa using lin (-1) 0 0
  let L : O.Space →ₗ[ℝ] O.src.Space :=
    { toFun := Q
      map_add' := fun u v => by simpa using lin 1 u v
      map_smul' := fun k u => by simpa [zero] using lin k u 0 }
  have norm (u : O.Space) : ‖L u‖ ≤ b * ‖u‖ := by
    have lim : Tendsto (fun M => b * M) (𝓝[>] ‖u‖) (𝓝 (b * ‖u‖)) := ((continuous_const.mul continuous_id).tendsto _).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto lim ?_
    filter_upwards [self_mem_nhdsWithin] with M hM
    obtain ⟨q, q1, q2⟩ := bd u hM
    have : Q u = q := source_ext h fun p h1 h2 => (hQ2 u p h1 h2).trans (q2 p h1 h2).symm
    change ‖Q u‖ ≤ _
    rwa [this]
  exact ⟨L.mkContinuous b norm, L.mkContinuous_norm_le hb norm, hQ2⟩

/-- **prop:operator on one sheet.** If the chart `Y'` is compared with the catenoid with the error `ε`, then the difference of the operators is a bounded linear map of norm at most `A X^N ε`. -/
theorem exists_perturbation_map {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) {δ C Λ0 c0 K1 : ℝ} (N0 : ℕ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hC : 1 ≤ C) (hΛ0 : 0 ≤ Λ0) (hc0 : 0 < c0) (hK1 : 1 ≤ K1) :
    ∃ (A : ℝ) (N : ℕ), 0 ≤ A ∧ ∀ (O : SheetOperatorData) {K r1 Kκ X ε : ℝ} {Y' : ℝ × ℝ → ExteriorAmbient}, O.α = α → O.δ = δ → O.c0 = c0 → O.Admissible C Λ0 K r1 Kκ →
      1 / |O.T.d| ≤ X → r1⁻¹ ≤ K1 * X ^ N0 → K ≤ K1 * X ^ N0 → 0 ≤ ε → (∀ t θ, Y' (t, θ + 2 * Real.pi) = Y' (t, θ)) →
      (∀ (K' : ℝ) (ρ : ℝ × ℝ → ℝ), 0 < K' → (∀ p ∈ openSheet (filledDoublingA O.T.d) (sheetTau O.T.tF) (mixAngle O.T.θF O.T.θH) (sheetHole O.R O.T.tF),
          ρ p ≤ K' ∧ ∀ j, ρ p ≤ K' * holeDist (sheetTau O.T.tF j) (mixAngle O.T.θF O.T.θH j) p) →
        SheetChartComparison α δ (filledDoublingA O.T.d) (sheetTau O.T.tF) (mixAngle O.T.θF O.T.θH) (sheetHole O.R O.T.tF) (filledDoublingScale O.T.d) ρ (90 * K') ε
          (fun p => annulusPosition (filledDoublingC O.T.d) p.1 p.2) Y') →
      ∃ L : O.Space →L[ℝ] O.src.Space, ‖L‖ ≤ A * X ^ N * ε ∧ O.IsPerturbation Y' L := by
  obtain ⟨A, N, hA, main⟩ := ReferenceSheet.exists_source_of_scaled_perturbation hα hα1 N0 hδ hδ1 hC hΛ0 hc0 hK1
  refine ⟨A, N, hA, fun O K r1 Kκ X ε Y' e1 e2 e3 h hX hr hK hε hY hcomp => ?_⟩
  subst e1 e2 e3
  have hX0 : 0 ≤ X := (by positivity : 0 ≤ 1 / |O.T.d|).trans hX
  exact exists_perturbation_of_sources h (by positivity) fun u M hM hb => main O.T O.𝔯 O.𝔯_nonneg O.pos h.small h.far h.top h.radii hX h.r1_pos h.r1_le h.one_le_K hr hK h.scale hM hε
    (O.isHeight u).regular (O.isHeight u).periodic hb hY hcomp
end SheetOperatorData

/-- **prop:operator on the sheets of the constructed stacking**: the perturbation is a bounded linear map of norm at most `A X^N √τ |log τ|²`. -/
theorem stacking_perturbation_map (n : ℕ → ℕ) (m : ℕ) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ d C₁ C Λ0 c0 K1 : ℝ} (N0 : ℕ) (hδ0 : 0 < δ) (hδ : δ < 1) (hd : 0 < d)
    (hC₁ : 0 ≤ C₁) (hC : 1 ≤ C) (hΛ0 : 0 ≤ Λ0) (hc0 : 0 < c0) (hK1 : 1 ≤ K1) :
    ∃ (A : ℝ) (N : ℕ), 0 ≤ A ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q : ℝ) (z : StackingNormalizedHeightInput n m), 0 < q → q ≤ 1 →
      ‖z.2.2‖ < |Real.log τ| → stackingPhaseMetricSeparated n m v z.2.1 d → stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| z →
      let β := stackingPhysicalRadialGrowth (m + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset n m v z) |Real.log τ|
      let a := stackingPhysicalAngle n m v z
      let s := stackingPhysicalWaist n m v q τ z
      let u := stackingSheetField (m + 2) (stackingHeightSourceCount n) a s β
      ∀ i : Fin (m + 2), let θ := markAngle (ell := m + 2) (k := i.val + 1) a
        ∀ Z : stackMarks (m + 2) (stackingHeightSourceCount n) (i.val + 1) → ℂ → ExteriorAmbient, (∀ j, CollarPiece (1 / 20) C₁ τ (θ j) (u (i.val + 1)) (Z j)) →
        ∀ (O : SheetOperatorData) (κ) (G) {K r1 Kκ X : ℝ}, O.α = α → O.δ = δ → O.c0 = c0 → O.R = stackingRadius |Real.log τ| →
          O.T = (stackingSheetData hα hα1 hδ0 hδ (stackingRadius |Real.log τ|) (stackHoles n m i) (stackAngles v z.2.1 i)).toSheet κ G → O.Admissible C Λ0 K r1 Kκ →
          1 / |O.T.d| ≤ X → r1⁻¹ ≤ K1 * X ^ N0 → K ≤ K1 * X ^ N0 →
          ∃ L : O.Space →L[ℝ] O.src.Space, ‖L‖ ≤ A * X ^ N * (Real.sqrt τ * |Real.log τ| ^ 2) ∧ O.IsPerturbation (stackChart τ θ (u (i.val + 1)) Z) L := by
  obtain ⟨A, N, hA, main⟩ := stacking_reference_sheet_perturbation n m hα hα1 N0 hδ0 hδ hd hC₁ hC hΛ0 hc0 hK1
  refine ⟨A, N, hA, ?_⟩
  filter_upwards [main] with τ main
  intro v q z hq hq1 hz sep data β a s u i θ Z hZ O κ G K r1 Kκ X e1 e2 e3 e4 e5 h hX hr hK
  obtain ⟨⟨T, R, pos, α', δ'⟩, c0', 𝔯, h𝔯⟩ := O
  dsimp only at e1 e2 e3 e4 e5
  subst e1 e2 e3 e4 e5
  have hX0 : 0 ≤ X := le_trans (one_div_nonneg.mpr (abs_nonneg _)) hX
  exact SheetOperatorData.exists_perturbation_of_sources h (by positivity) fun w M hM hb =>
    main v q z hq hq1 hz sep data i Z hZ κ G 𝔯 h𝔯 h.small h.radii hX h.r1_pos h.r1_le h.one_le_K hr hK h.scale hM (SheetHeightData.isHeight _ w).regular (SheetHeightData.isHeight _ w).periodic hb


end Steklov.Realization.Analytic
