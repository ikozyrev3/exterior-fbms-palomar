module

public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import SteklovLean.Realization.Nonlinear.SheetRemainder

@[expose] public section

/-! **lem:nonlinear on one sheet, in the spaces of def:broken.** `exists_remainder_map`: if the chart of a sheet satisfies `SheetQuadratic`, then on a ball of the height space `O.Space` the remainder
`𝔯² (Ω H(M_u) - Ω H(M) - Ω J Ω⁻¹ u)` is an element of the source space `O.src.Space`, and the quadratic estimate holds in the norms of these spaces. -/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff NNReal
open SteklovLean.Realization.Finite
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets Analytic.Holder Analytic.Neck Analytic.Interface
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local instance localInstance_ab16dd08_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The remainder of the zero height is zero. -/
theorem chartRemainder_zero (β : Phase × ℝ → Phase) (X : ℝ × ℝ → ExteriorAmbient) (R : ℝ) (p : ℝ × ℝ) : Nonlinear.chartRemainder β X R (fun _ => 0) p = 0 := by
  have v : vjet (fun _ : ℝ × ℝ => (0 : ℝ)) p = fun _ => 0 := by
    funext m
    rw [vjet_eq_smoothJet contDiffAt_const, smoothJet_zero (Eventually.of_forall fun _ => rfl)]
  have j (a : Entry → ℝ) : conjJacobi a (fun _ => 0) = 0 := by
    have : prodJet (Jets.recip a) (fun _ => (0 : ℝ)) = fun _ => 0 := by funext m; fin_cases m <;> simp [prodJet]
    simp [conjJacobi, jacobi, this]
  simp only [Nonlinear.chartRemainder, v, j]
  ring

/-- **lem:nonlinear on one sheet.** `μ` is the weight constant of `SheetQuadratic`; the ball is `217600 ‖u‖ < ρ₀ min(1, μ)`. -/
theorem exists_remainder_map {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) {δ C Λ0 c0 K1 : ℝ} (N0 : ℕ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hC : 1 ≤ C) (hΛ0 : 0 ≤ Λ0) (hc0 : 0 < c0) (hK1 : 1 ≤ K1) :
    ∃ (A : ℝ) (N : ℕ), 0 ≤ A ∧ ∀ (O : SheetOperatorData) {K r1 Kκ X μ ρ₀ K₀ : ℝ} {β : Phase × ℝ → Phase} {Y : ℝ × ℝ → ExteriorAmbient}, O.α = α → O.δ = δ → O.c0 = c0 → O.Admissible C Λ0 K r1 Kκ →
      1 / |O.T.d| ≤ X → r1⁻¹ ≤ K1 * X ^ N0 → K ≤ K1 * X ^ N0 → 0 < μ → 0 < ρ₀ → 0 ≤ K₀ → (∀ t θ, Y (t, θ + 2 * Real.pi) = Y (t, θ)) →
      (∀ (K' : ℝ) (ρ : ℝ × ℝ → ℝ), 0 < K' → (∀ p ∈ openSheet (filledDoublingA O.T.d) (sheetTau O.T.tF) (mixAngle O.T.θF O.T.θH) (sheetHole O.R O.T.tF),
          ρ p ≤ K' ∧ ∀ j, ρ p ≤ K' * holeDist (sheetTau O.T.tF j) (mixAngle O.T.θF O.T.θH j) p) →
        SheetQuadratic β α δ (filledDoublingA O.T.d) (sheetTau O.T.tF) (mixAngle O.T.θF O.T.θH) (sheetHole O.R O.T.tF) (filledDoublingScale O.T.d) ρ (90 * K') μ ρ₀ K₀ Y) →
      ∃ Q : O.Space → O.src.Space, Q 0 = 0 ∧
        (∀ u, 217600 * ‖u‖ < ρ₀ * min 1 μ → ∀ p, filledDoublingA O.T.d < p.1 → O.T.outside O.R p →
          O.src.toFun (Q u) (sheetJetPoint (filledDoublingA O.T.d) p) = O.𝔯 (sheetJetPoint (filledDoublingA O.T.d) p) ^ 2 * Nonlinear.chartRemainder β Y 1 (O.toFun u) p) ∧
        ∀ u u', 217600 * ‖u‖ < ρ₀ * min 1 μ → 217600 * ‖u'‖ < ρ₀ * min 1 μ → ‖Q u - Q u'‖ ≤ A * X ^ N * (K₀ / μ) * ((‖u‖ + ‖u'‖) * ‖u - u'‖) := by
  classical
  obtain ⟨A, N, hA, main⟩ := exists_source_of_scaled_patches (α := α) hα hα1 N0 hδ hδ1 hC hΛ0 hc0 hK1
  refine ⟨A * 217600 ^ 2, N, by positivity, ?_⟩
  intro O K r1 Kκ X μ ρ₀ K₀ β Y e1 e2 e3 h hX hr hK hμ hρ₀ hK₀ hY quad
  subst e1 e2 e3
  have hX0 : 0 ≤ X := (by positivity : 0 ≤ 1 / |O.T.d|).trans hX
  have hP := h.pieces
  have a0 : 0 ≤ filledDoublingA O.T.d := filledDoublingA_nonneg O.T.le_half
  have S0 : 0 ≤ filledDoublingT O.T.d + 12 := a0.trans hP.left.le
  have ht (u : O.Space) {M : ℝ} (hM : ‖u‖ < M) : IsSheetHeight O.α O.δ (filledDoublingA O.T.d) (filledDoublingT O.T.d + 12) (sheetTau O.T.tF) (mixAngle O.T.θF O.T.θH) (sheetHole O.R O.T.tF) O.T.κ (O.toFun u) M :=
    ⟨fun p hp => ((O.isHeight u).regular p ⟨hp.1.le, hp.2⟩).interior hp.1, (O.isHeight u).periodic, O.bound_of_lt hM⟩
  -- the source of the difference of two remainders
  have ex (u u' : O.Space) {M M' e : ℝ} (hu : ‖u‖ < M) (hu' : ‖u'‖ < M') (he : ‖u - u'‖ < e) (s : 217600 * M ≤ ρ₀ * min 1 μ) (s' : 217600 * M' ≤ ρ₀ * min 1 μ) :
      ∃ q : O.src.Space, ‖q‖ ≤ A * X ^ N * (217600 ^ 2 * (K₀ / μ * ((M + M') * e))) ∧ ∀ p, filledDoublingA O.T.d < p.1 → O.T.outside O.R p →
        O.src.toFun q (sheetJetPoint (filledDoublingA O.T.d) p) = O.𝔯 (sheetJetPoint (filledDoublingA O.T.d) p) ^ 2 *
          (Nonlinear.chartRemainder β Y 1 (O.toFun u) p - Nonlinear.chartRemainder β Y 1 (O.toFun u') p) := by
    have hM := (norm_nonneg u).trans hu.le
    have hM' := (norm_nonneg u').trans hu'.le
    have he0 := (norm_nonneg _).trans he.le
    have hdf : IsSheetHeight O.α O.δ (filledDoublingA O.T.d) (filledDoublingT O.T.d + 12) (sheetTau O.T.tF) (mixAngle O.T.θF O.T.θH) (sheetHole O.R O.T.tF) O.T.κ (fun q => O.toFun u q - O.toFun u' q) e := by
      have := ht (u - u') he
      rwa [map_sub] at this
    exact main O.T O.𝔯 O.𝔯_nonneg O.pos h.small h.far h.top h.radii hX h.r1_pos h.r1_le h.one_le_K hr hK h.scale (by positivity)
      (fun t θ => by rw [chartRemainder_periodic hY (O.isHeight u).periodic, chartRemainder_periodic hY (O.isHeight u').periodic])
      fun K' ρ hK' hρ => (quad K' ρ hK' hρ).patchBound a0 hα hα1 S0 hδ hδ1 hP hμ hρ₀ hK₀ hM hM' he0 (ht u hu) (ht u' hu') hdf s s'
  have z0 : ‖(0 : O.Space)‖ = 0 := norm_zero
  have ball0 : 0 < ρ₀ * min 1 μ := by positivity
  have t0 : O.toFun 0 = fun _ => 0 := by rw [map_zero]; rfl
  have mk (u : O.Space) : ∃ q : O.src.Space, (217600 * ‖u‖ < ρ₀ * min 1 μ → ∀ p, filledDoublingA O.T.d < p.1 → O.T.outside O.R p →
      O.src.toFun q (sheetJetPoint (filledDoublingA O.T.d) p) = O.𝔯 (sheetJetPoint (filledDoublingA O.T.d) p) ^ 2 * Nonlinear.chartRemainder β Y 1 (O.toFun u) p) := by
    by_cases hb : 217600 * ‖u‖ < ρ₀ * min 1 μ
    · obtain ⟨q, -, q2⟩ := ex u 0 (M := ρ₀ * min 1 μ / 217600) (M' := ρ₀ * min 1 μ / 217600) (e := ‖u - 0‖ + 1) (by rw [lt_div_iff₀ (by norm_num)]; linarith) (by rw [z0]; positivity) (by linarith)
        (by linarith) (by linarith)
      refine ⟨q, fun _ p h1 h2 => ?_⟩
      rw [q2 p h1 h2, t0, chartRemainder_zero, sub_zero]
    · exact ⟨0, fun hb' => absurd hb' hb⟩
  choose Q hQ using mk
  refine ⟨Q, ?_, hQ, fun u u' hu hu' => ?_⟩
  · refine SheetOperatorData.source_ext h fun p h1 h2 => ?_
    rw [hQ 0 (by rw [z0, mul_zero]; exact ball0) p h1 h2, t0, chartRemainder_zero, map_zero, mul_zero]; rfl
  · have lim : Tendsto (fun x : ℝ => A * X ^ N * (217600 ^ 2 * (K₀ / μ * ((‖u‖ + x + (‖u'‖ + x)) * (‖u - u'‖ + x))))) (𝓝[>] 0) (𝓝 (A * X ^ N * (217600 ^ 2 * (K₀ / μ * ((‖u‖ + 0 + (‖u'‖ + 0)) * (‖u - u'‖ + 0)))))) :=
      ((by fun_prop : Continuous fun x : ℝ => A * X ^ N * (217600 ^ 2 * (K₀ / μ * ((‖u‖ + x + (‖u'‖ + x)) * (‖u - u'‖ + x))))).tendsto 0).mono_left nhdsWithin_le_nhds
    have fin := ge_of_tendsto (b := ‖Q u - Q u'‖) lim (by
      have p1 : 0 < ρ₀ * min 1 μ / 217600 - ‖u‖ := by rw [sub_pos, lt_div_iff₀ (by norm_num)]; linarith
      have p2 : 0 < ρ₀ * min 1 μ / 217600 - ‖u'‖ := by rw [sub_pos, lt_div_iff₀ (by norm_num)]; linarith
      filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds p1).filter_mono nhdsWithin_le_nhds, (eventually_lt_nhds p2).filter_mono nhdsWithin_le_nhds] with x hx x1 x2
      change 0 < x at hx
      obtain ⟨q, q1, q2⟩ := ex u u' (M := ‖u‖ + x) (M' := ‖u'‖ + x) (e := ‖u - u'‖ + x) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      have : Q u - Q u' = q := SheetOperatorData.source_ext h fun p h1 h2 => by
        rw [q2 p h1 h2, map_sub, Pi.sub_apply, hQ u hu p h1 h2, hQ u' hu' p h1 h2]; ring
      rwa [this])
    refine fin.trans (le_of_eq ?_)
    ring


end Steklov.Realization.Nonlinear
