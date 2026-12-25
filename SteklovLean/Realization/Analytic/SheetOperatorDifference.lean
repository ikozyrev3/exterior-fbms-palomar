module

public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import SteklovLean.Realization.Analytic.SheetPerturbationMap

@[expose] public section

/-! **lem:continuity: the operators of one sheet for a family of charts.** On a fixed sheet the difference of the operators of two charts is a bounded linear map between the height space and the source space, of norm at most
`B ε` if the charts are compared with the error `ε`. So the operators of a continuous family of charts are continuous in the operator norm, and exist for the whole family if they exist for one member. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Jets Metric Interface SteklovLean.Realization.Finite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local instance localInstance_a08f3b5a_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

namespace SheetOperatorData
variable {O : SheetOperatorData} {C Λ0 K r1 Kκ : ℝ}

/-- The scale function of the source space in the coordinates of the sheet. -/
def weight (O : SheetOperatorData) (p : ℝ × ℝ) : ℝ := O.src.ρ (sheetJetPoint (filledDoublingA O.T.d) p)

/-- `L` is the difference `u ↦ 𝔯² (J_Y - J_{Y'}) u` on the sheet. -/
def IsDifference (O : SheetOperatorData) (Y Y' : ℝ × ℝ → ExteriorAmbient) (L : O.Space →L[ℝ] O.src.Space) : Prop :=
  ∀ u p, filledDoublingA O.T.d < p.1 → O.T.outside O.R p → O.src.toFun (L u) (sheetJetPoint (filledDoublingA O.T.d) p) =
    O.𝔯 (sheetJetPoint (filledDoublingA O.T.d) p) ^ 2 * (chartJacobi Y (O.toFun u) p - chartJacobi Y' (O.toFun u) p)

theorem IsPerturbation.add {Y Y' : ℝ × ℝ → ExteriorAmbient} {L L' : O.Space →L[ℝ] O.src.Space} (h : O.IsPerturbation Y L) (h' : O.IsDifference Y Y' L') : O.IsPerturbation Y' (L + L') := fun u p h1 h2 => by
  change O.src.toFun (L u + L' u) _ = _
  rw [map_add, Pi.add_apply, h u p h1 h2, h' u p h1 h2]
  ring

/-- **The bound of the weight on the open sheet.** -/
theorem exists_weight_bound (h : O.Admissible C Λ0 K r1 Kκ) : ∃ W : ℝ, 0 < W ∧ ∀ p ∈ openSheet (filledDoublingA O.T.d) (sheetTau O.T.tF) (mixAngle O.T.θF O.T.θH) (sheetHole O.R O.T.tF), O.weight p ≤ W := by
  have up := ReferenceSheet.source_isUpperScale (α := O.α) (δ := O.δ) (c0 := O.c0) h.one_le_C h.Λ0_nonneg O.𝔯 O.𝔯_nonneg O.pos h.small h.far h.top h.radii le_rfl h.r1_pos h.r1_le h.one_le_K h.scale
  exact ⟨_, by linarith [up.one_le], fun p hp => up.le p hp⟩

/-- **The source `𝔯² (J_Y - J_{Y'}) u`** for two charts that are compared on the patches of the sheet. -/
theorem exists_difference_source (h : O.Admissible C Λ0 K r1 Kκ) {Kp : ℝ} (hKp : 1 ≤ Kp) : ∃ B : ℝ, 0 ≤ B ∧ ∀ {ε : ℝ} {Y Y' : ℝ × ℝ → ExteriorAmbient}, 0 ≤ ε → (∀ t θ, Y (t, θ + 2 * Real.pi) = Y (t, θ)) →
    (∀ t θ, Y' (t, θ + 2 * Real.pi) = Y' (t, θ)) → SheetChartComparison O.α O.δ (filledDoublingA O.T.d) (sheetTau O.T.tF) (mixAngle O.T.θF O.T.θH) (sheetHole O.R O.T.tF) (filledDoublingScale O.T.d) O.weight Kp ε Y Y' →
      ∀ (u : O.Space) (M : ℝ), 0 ≤ M → O.Bound (O.toFun u) M → ∃ q : O.src.Space, ‖q‖ ≤ B * ε * M ∧ ∀ p, filledDoublingA O.T.d < p.1 → O.T.outside O.R p →
        O.src.toFun q (sheetJetPoint (filledDoublingA O.T.d) p) = O.𝔯 (sheetJetPoint (filledDoublingA O.T.d) p) ^ 2 * (chartJacobi Y (O.toFun u) p - chartJacobi Y' (O.toFun u) p) := by
  obtain ⟨⟨T, R, hR, α, δ⟩, c0, 𝔯, h𝔯⟩ := O
  have hP := ReferenceSheet.sheetPieces hR h.small h.far h.top h.radii
  have hd0 := T.pole.le
  have hd := T.le_half
  have hA := filledDoublingA_nonneg hd
  have hS0 : 0 ≤ filledDoublingT T.d + 12 := hA.trans hP.left.le
  have up := ReferenceSheet.source_isUpperScale (α := α) (δ := δ) (c0 := c0) h.one_le_C h.Λ0_nonneg 𝔯 h𝔯 hR h.small h.far h.top h.radii le_rfl h.r1_pos h.r1_le h.one_le_K h.scale
  have hY1 : 1 ≤ 1 / |T.d| := T.pole.one_le_inv hd
  set Lm := 3 * Real.exp 12 * (1 / |T.d|) ^ 10 with hLm
  have hLm1 : 1 ≤ Lm := one_le_mul_of_one_le_of_one_le (by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 12)]) (one_le_pow₀ hY1)
  have hL (t : ℝ) (h1 : filledDoublingA T.d ≤ t) (h2 : t ≤ filledDoublingT T.d + 12) : filledDoublingScale T.d t ≤ Lm := (filledDoublingScale_truncated_bound T.pole hd h1 h2).2
  have hτ (j : Fin T.γ ⊕ Fin T.β) : filledDoublingA T.d ≤ sheetTau T.tF j := by rcases hP.side j with h | h <;> linarith
  have hmix := h.scale.isMixScale hd0 hd hτ (fun j => by linarith [hP.top j]) h.one_le_C h.one_le_K h.r1_le h.Λ0_nonneg hLm1 hL
  let D := T.sourceData R α δ c0 𝔯 h𝔯
  have hpos (P : FilledCylinder (filledDoublingA T.d)) (hp : P ∈ sheetClosedDomain D.τ D.c D.Sh) : 0 < D.ρ P :=
    div_pos (h.scale.pos hd0 hd (by linarith [h.one_le_C]) (by linarith [h.one_le_K]) hP.hole_pos hp) (filledDoublingScale_pos_all hd0 hd _)
  have hcont : ContinuousOn D.ρ (sheetClosedDomain D.τ D.c D.Sh) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := ⟨_, up.lip_nonneg⟩) fun P hp P' hp' => ?_).continuousOn
    rw [Real.dist_eq]
    exact hmix.lipschitz P P' hp hp'
  refine ⟨|patchAssemblyConstant δ (filledDoublingT T.d + 12) c0 Kp (2 * Lm * Λ0 + 2 * (K + C * Lm))|, abs_nonneg _, fun {ε Y Y'} hε hY hY' cmp u M hM hb => ?_⟩
  have hh := (SheetHeightData.mk T R hR α δ).isHeight u
  have hu : IsSheetHeight α δ (filledDoublingA T.d) (filledDoublingT T.d + 12) (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) T.κ ((SheetHeightData.mk T R hR α δ).toFun u) M :=
    ⟨fun p hp => (hh.regular p ⟨hp.1.le, hp.2⟩).interior hp.1, hh.periodic, hb⟩
  obtain ⟨g, hg1, hg2⟩ := exists_source_of_charts (κ := T.κ) (lam := filledDoublingScale T.d) D hA h.α_pos h.α_lt.le hM hS0 h.δ_nonneg h.δ_le h.c0_pos
    hKp hε hP hu up hpos hcont (fun t _ => filledDoublingScale_pos_all hd0 hd t) (fun t t' _ _ h => filledDoublingScale_sub_le hd0 hd h) hY hY' cmp
  refine ⟨g, hg1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hε) hM), fun p hp hout => (hg2 p ⟨hp, hout.2⟩).trans ?_⟩
  have hfst : (sheetJetPoint (filledDoublingA T.d) p).1.val = p.1 := halfLineRetraction_eq hp.le
  have e : D.ρ (sheetJetPoint (filledDoublingA T.d) p) = 𝔯 (sheetJetPoint (filledDoublingA T.d) p) / filledDoublingScale T.d p.1 := by
    change 𝔯 _ / filledDoublingScale T.d (sheetJetPoint (filledDoublingA T.d) p).1.val = _
    rw [hfst]
  rw [e, div_mul_cancel₀ _ (filledDoublingScale_pos_all hd0 hd p.1).ne']

/-- **The difference of the operators of two charts is a bounded linear map** of norm at most `B ε`. -/
theorem exists_difference_map (h : O.Admissible C Λ0 K r1 Kκ) {Kp : ℝ} (hKp : 1 ≤ Kp) : ∃ B : ℝ, 0 ≤ B ∧ ∀ {ε : ℝ} {Y Y' : ℝ × ℝ → ExteriorAmbient}, 0 ≤ ε → (∀ t θ, Y (t, θ + 2 * Real.pi) = Y (t, θ)) →
    (∀ t θ, Y' (t, θ + 2 * Real.pi) = Y' (t, θ)) → SheetChartComparison O.α O.δ (filledDoublingA O.T.d) (sheetTau O.T.tF) (mixAngle O.T.θF O.T.θH) (sheetHole O.R O.T.tF) (filledDoublingScale O.T.d) O.weight Kp ε Y Y' →
      ∃ L : O.Space →L[ℝ] O.src.Space, ‖L‖ ≤ B * ε ∧ O.IsDifference Y Y' L := by
  obtain ⟨B, hB, src⟩ := exists_difference_source h hKp
  refine ⟨B, hB, fun {ε Y Y'} hε hY hY' cmp => ?_⟩
  have hb : 0 ≤ B * ε := mul_nonneg hB hε
  have bd (u : O.Space) {M : ℝ} (hM : ‖u‖ < M) := src hε hY hY' cmp u M ((norm_nonneg u).trans hM.le) (O.bound_of_lt hM)
  choose Q hQ1 hQ2 using fun u : O.Space => bd u (lt_add_one ‖u‖)
  have lin (k : ℝ) (u v : O.Space) : Q (k • u + v) = k • Q u + Q v := by
    refine source_ext h fun p h1 h2 => ?_
    have e : O.toFun (k • u + v) = fun p => k * O.toFun u p + O.toFun v p := by rw [map_add, map_smul]; rfl
    have cu := ((O.isHeight u).regular p h2).interior h1
    have cv := ((O.isHeight v).regular p h2).interior h1
    have e' : O.src.toFun (k • Q u + Q v) = fun p => k * O.src.toFun (Q u) p + O.src.toFun (Q v) p := by rw [map_add, map_smul]; rfl
    rw [hQ2 _ p h1 h2, e']
    beta_reduce
    rw [hQ2 u p h1 h2, hQ2 v p h1 h2, e, chartJacobi_combination Y k cu cv, chartJacobi_combination Y' k cu cv]
    ring
  have zero : Q 0 = 0 := by simpa using lin (-1) 0 0
  let L : O.Space →ₗ[ℝ] O.src.Space :=
    { toFun := Q
      map_add' := fun u v => by simpa using lin 1 u v
      map_smul' := fun k u => by simpa [zero] using lin k u 0 }
  have norm (u : O.Space) : ‖L u‖ ≤ B * ε * ‖u‖ := by
    have lim : Tendsto (fun M => B * ε * M) (𝓝[>] ‖u‖) (𝓝 (B * ε * ‖u‖)) := ((continuous_const.mul continuous_id).tendsto _).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto lim ?_
    filter_upwards [self_mem_nhdsWithin] with M hM
    obtain ⟨q, q1, q2⟩ := bd u hM
    have : Q u = q := source_ext h fun p h1 h2 => (hQ2 u p h1 h2).trans (q2 p h1 h2).symm
    change ‖Q u‖ ≤ _
    rwa [this]
  exact ⟨L.mkContinuous _ norm, L.mkContinuous_norm_le hb norm, hQ2⟩

/-- **Continuity of the operators of a family of charts on one sheet.** If the charts converge on the patches at every member of the connected set `S` of parameters and the perturbation is bounded for one member, it is bounded for
all members and continuous in the operator norm. -/
theorem exists_continuous_family {P : Type*} [TopologicalSpace P] {S : Set P} (hS : IsPreconnected S) (h : O.Admissible C Λ0 K r1 Kκ) {X : P → ℝ × ℝ → ExteriorAmbient}
    (per : ∀ F ∈ S, ∀ t θ, X F (t, θ + 2 * Real.pi) = X F (t, θ))
    (cont : ∀ F₀ ∈ S, ∃ Kp : ℝ, 1 ≤ Kp ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ F in 𝓝[S] F₀, SheetChartComparison O.α O.δ (filledDoublingA O.T.d) (sheetTau O.T.tF) (mixAngle O.T.θF O.T.θH) (sheetHole O.R O.T.tF)
      (filledDoublingScale O.T.d) O.weight Kp ε (X F₀) (X F)) {F₁ : P} (hF₁ : F₁ ∈ S) {L₁ : O.Space →L[ℝ] O.src.Space} (hL₁ : O.IsPerturbation (X F₁) L₁) :
    ∃ L : P → O.Space →L[ℝ] O.src.Space, ContinuousOn L S ∧ ∀ F ∈ S, O.IsPerturbation (X F) (L F) := by
  have near (F₀) (hF₀ : F₀ ∈ S) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ F in 𝓝[S] F₀, ∃ D : O.Space →L[ℝ] O.src.Space, ‖D‖ ≤ ε ∧ O.IsDifference (X F₀) (X F) D := by
    obtain ⟨Kp, hKp, cont⟩ := cont F₀ hF₀
    obtain ⟨B, hB, map⟩ := exists_difference_map h hKp
    filter_upwards [cont (ε / (B + 1)) (by positivity), self_mem_nhdsWithin] with F hF hFS
    obtain ⟨D, h1, h2⟩ := map (by positivity) (per F₀ hF₀) (per F hFS) hF
    refine ⟨D, h1.trans ?_, h2⟩
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have neg {Y Y' : ℝ × ℝ → ExteriorAmbient} {D : O.Space →L[ℝ] O.src.Space} (h : O.IsDifference Y Y' D) : O.IsDifference Y' Y (-D) := fun u p h1 h2 => by
    change O.src.toFun (-(D u)) _ = _
    rw [map_neg, Pi.neg_apply, h u p h1 h2]
    ring
  have all (F) (hF : F ∈ S) : ∃ L, O.IsPerturbation (X F) L := by
    refine (hS.induction₂ (fun F F' => (∃ L, O.IsPerturbation (X F) L) ↔ ∃ L, O.IsPerturbation (X F') L) (fun F₀ hF₀ => ?_) (fun _ _ _ _ _ _ a b => a.trans b) (fun _ _ _ _ a => a.symm) hF₁ hF).mp ⟨L₁, hL₁⟩
    filter_upwards [near F₀ hF₀ 1 one_pos] with F ⟨D, _, hD⟩
    exact ⟨fun ⟨L, hL⟩ => ⟨_, hL.add hD⟩, fun ⟨L, hL⟩ => ⟨_, hL.add (neg hD)⟩⟩
  classical
  let L : P → O.Space →L[ℝ] O.src.Space := fun F => if hF : F ∈ S then (all F hF).choose else 0
  have hL (F) (hF : F ∈ S) : O.IsPerturbation (X F) (L F) := by
    have : L F = (all F hF).choose := dif_pos hF
    rw [this]
    exact (all F hF).choose_spec
  refine ⟨L, fun F₀ hF₀ => ?_, hL⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [near F₀ hF₀ (ε / 2) (by positivity), self_mem_nhdsWithin] with F ⟨D, h1, h2⟩ hF
  have e : L F = L F₀ + D := (hL F hF).unique h ((hL F₀ hF₀).add h2)
  rw [e, dist_eq_norm, add_sub_cancel_left]
  linarith


end SheetOperatorData
end Steklov.Realization.Analytic
