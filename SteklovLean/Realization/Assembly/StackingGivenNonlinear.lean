module

public import SteklovLean.Realization.Analytic.GluedSurface
public import SteklovLean.Realization.Analytic.MatchedGlued
public import SteklovLean.Realization.Analytic.StackingOperator
public import SteklovLean.Realization.Nonlinear.BrokenRemainder
public import SteklovLean.Realization.Nonlinear.NeckNonlinear
public import SteklovLean.Realization.Nonlinear.StackingRemainderMap

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! # lem:nonlinear for the stackings in given charts of the collars

`stacking_glued_nonlinear` chooses the charts of the collars. For the continuity in the force the charts must be the explicit ones, so the same statement is
proved here for any given charts. The proof is that of `stacking_glued_nonlinear`. -/
noncomputable section
open scoped NNReal Topology ContDiff
open Filter
namespace SteklovLean.Realization.Assembly
open Steklov.Realization.Analytic Steklov.Realization.Nonlinear
open Holder Neck Collar Jets Set Interface Function Metric
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.StackOuter hiding planeC
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
local instance localInstance_f40ab0f8_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

open SteklovLean.Realization.Finite.FreeBoundary
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

section
variable {n : ℕ → ℕ} {m : ℕ}

/-- The bridges of `IsStackingBridgesQuadratic` without a statement about the collars. -/
def IsStackingBridgesGiven (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (z : StackingNormalizedHeightInput n m) (q τ : ℝ) (A r₀ β : ℝ)
    (B : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ → ℝ → ℝ) (gap : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℂ → ℝ)
    (outer : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ → ℝ × ℝ → ℝ) : Prop :=
  let α := stackingPhysicalRadialGrowth (m + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset n m v z) |Real.log τ|
  let a := stackingPhysicalAngle n m v z
  let s := stackingPhysicalWaist n m v q τ z
  let u := stackingSheetField (m + 2) (stackingHeightSourceCount n) a s α
  ∀ i, 0 < i ∧ i < m + 2 → ∀ j, halfInnerData A r₀ τ (s i j) (stackGapSlope (m + 2) a s α i j) β (B i j) (gap i j) ∧
    (∀ sign y : ℝ, Real.sqrt τ < |y| → |y| < 4 * Real.sqrt τ → edgeNeumann (fun x => uncurry (B i j) x + sign * gapPlane (gap i j) x) y) ∧
    ∀ sign : ℝ, |sign| = 1 → ∃ g₀, stackSheetGraph (a i j) (stackMiddle a u i j) (stackMiddleSlope a u i j) (Real.sqrt τ) (u (stackSide i sign))
        (stackBase a (m + 2) (Real.sqrt τ) (stackSide i sign)) g₀ (outer i j sign)

end

/-- **prop:operator and lem:nonlinear for the stacking in given charts of the collars**: any charts with the estimates `CollarPiece` and `ChartPieceQuadratic`. This is `stacking_glued_nonlinear`, whose charts are not specified. -/
theorem stacking_given_nonlinear {rad : ℝ} {U : Set Phase} {flow : Phase × ℝ → Phase} (fl : auxiliaryFlow rad U flow) (hflow : ContDiffOn ℝ ∞ flow (U ×ˢ ball (0 : ℝ) rad)) (hrad : 0 < rad)
    (hU : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ U) (n : ℕ → ℕ) (m : ℕ) (χ : ForceProfileCutoff) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (N0 : ℕ) {C K1 Λ0 c0 : ℝ} (hC : 1 ≤ C)
    (hK1 : 1 ≤ K1) (hΛ0 : 0 ≤ Λ0) (hc0 : 0 < c0) {q d Ch : ℝ} (hq : 0 < q) (hq1 : q < 1) (hd : 0 < d) {A₀ r₀ C₁ : ℝ} (hr₀ : 0 < r₀) (hC₁ : 0 < C₁) {ρ₁ K₁ : ℝ} (hρ₁ : 0 < ρ₁) (hK₁ : 0 ≤ K₁) :
    ∃ (E A ρ D : ℝ) (N l : ℕ), 0 ≤ E ∧ 0 ≤ A ∧ 0 < ρ ∧ 0 ≤ D ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (z : StackingNormalizedHeightInput n m),
      z.1 = 1 / |Real.log τ| → ‖z.2.2‖ ≤ Ch → stackingPhaseMetricSeparated n m v z.2.1 d → stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| z →
      ∃ (hR : 0 < stackingRadius |Real.log τ|) (hF : ∀ e : Empty, neckDNThreshold ≤ (e.elim : ℝ)) (hH : ∀ e, neckDNThreshold ≤ stackingCutLength |Real.log τ| (bridgeWeight v q τ z e)),
      ∀ B gap outer, IsStackingBridgesGiven v z q τ A₀ r₀ α B gap outer → ∀ Z : StackBridge n m × Bool → ℂ → ExteriorAmbient, IsStackingChartFamily v z q τ (2 * C₁) B gap outer Z →
        (∀ x : StackBridge n m × Bool, CollarPiece (1 / 20) C₁ τ (stackingPhysicalAngle n m v z (x.1.1.val + 1) x.1.2).toReal
            (stackingSheetField (m + 2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v z) (stackingPhysicalWaist n m v q τ z)
              (stackingPhysicalRadialGrowth (m + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset n m v z) |Real.log τ|) ((endSheet x).val + 1)) (Z x)) →
        (∀ x, ChartPieceQuadratic flow ρ₁ K₁ (1 / 20) (Real.artanh (4 / 5)) (4 / 5) (Real.artanh (4 / 5)) (4 / 5) (5 / 2 * Real.sqrt τ) (Z x)) →
        StackingCutsMeet v z q τ χ.χ ψ B gap outer Z ∧
        ∃ κ G, (∀ i w, G i w = (stackingSheets hα hα1 hδ hδ1 v z τ i).matrix.mulVec w) ∧
          (∀ i, SheetHeightRadii (sheetTau (stackingSheets hα hα1 hδ hδ1 v z τ i).tF) (mixAngle (stackingSheets hα hα1 hδ hδ1 v z τ i).θF (stackingSheets hα hα1 hδ hδ1 v z τ i).θH)
          (sheetHole (stackingRadius |Real.log τ|) (stackingSheets hα hα1 hδ hδ1 v z τ i).tF) (κ i) (l * (1 + |Real.log (stackingRadius |Real.log τ|)|) ^ l)) ∧
          let T : Fin (m + 2) → ReferenceSheet := fun i => (stackingSheets hα hα1 hδ hδ1 v z τ i).toSheet (κ i) (G i)
          ∀ (𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ)
            (h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole (stackingRadius |Real.log τ|) (T i).tF), 0 ≤ 𝔯 i p) {K r1 : Fin (m + 2) → ℝ},
            IsReferenceScaleFamily T (stackingRadius |Real.log τ|) C Λ0 K1 (25 / 7) N0 K r1 𝔯 →
            (stackingCharts hα hα1 hδ hδ1 v z q τ χ.χ ψ B gap outer Z κ G).HasGluedOperator hF hH hR δ c0 𝔯 h𝔯 χ hα1.le (noFullEnds _) (stackEnds n m) (E * (Real.sqrt τ * |Real.log τ| ^ 2))
              (A * |Real.log τ| ^ N) ∧
            (stackingCharts hα hα1 hδ hδ1 v z q τ χ.χ ψ B gap outer Z κ G).HasRemainder (α := α) hF hH hR δ c0 𝔯 h𝔯 flow (ρ * τ) (D / τ) := by
  have hm : 0 < forceMass χ.χ := force_mass_pos χ.smooth.continuous χ.nonneg χ.tsupport_subset χ.nonzero
  obtain ⟨A, N, A', N', s0, B₀, k, hA, hA', hB₀, ref⟩ := stacking_reference_operator χ hα hα1 hδ hδ1 hd (w0 := q ^ m / 2) (w1 := 2) (by positivity) N0 hC hK1 hΛ0 hc0 (stackHoles n m)
  obtain ⟨C₂, hC₂, neck⟩ := Jets.stacking_neck_maps χ.smooth χ.even χ.tsupport_subset χ.nonneg hm hψ h0 h1 hM (A := A₀) hr₀ (show 0 < α from hα) hα1
  obtain ⟨C₃, hC₃, cut⟩ := CollarPiece.exists_flat_perturbation (σ := 1 / 20) (by norm_num) hC₁.le
  obtain ⟨B₁, N₁, hB₁, sheet⟩ := stacking_perturbation_map n m hα hα1 N0 hδ hδ1 hd hC₁.le hC hΛ0 hc0 hK1
  obtain ⟨ρN, CN, hρN, hCN, neckQ⟩ := stacking_necks_quadratic χ.smooth χ.even χ.tsupport_subset χ.nonneg hm hψ h0 h1 hM (A := A₀) hr₀ hα hα1 fl hflow hU
  obtain ⟨A₂, ρ₂, N₂, hA₂, hρ₂, sheetQ⟩ := stacking_remainder_map fl hflow hrad hU n m hα hα1 N0 hδ hδ1 hd hC hΛ0 hc0 hK1 hρ₁ hK₁
  let ρ := min (ρN * (q ^ m / 2)) ρ₂
  have hρ : 0 < ρ := lt_min (by positivity) hρ₂
  let D := 73728 * CN / (q ^ m / 2) + A₂ * (25 / 7) ^ N₂
  have hD : 0 ≤ D := by positivity
  let E := C₂ + C₃ + B₁ * (25 / 7) ^ N₁
  have hE : 0 ≤ E := by positivity
  let l : ℕ := max ⌈B₀⌉₊ k
  refine ⟨E, A, ρ, D, N, l, hE, hA, hρ, hD, ?_⟩
  have lt : Tendsto (fun τ : ℝ => |Real.log τ|) (𝓝[>] 0) atTop := tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  filter_upwards [neckQ, sheetQ, neck, cut, sheet, eventually_root_log_power (4 * A * E) (N + 2), root_log_small (show 0 < min (1 / 10) (1 / (10 * C₁)) by positivity), lt.eventually (eventually_operator_small hB₀ k),
    lt.eventually_ge_atTop (max (max s0 1) (max (4 * Ch) (Ch + 1))), self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)]
    with τ neckQ sheetQ neck cut sheet small sl opsmall hs (ht : 0 < τ) (ht1 : τ < 1)
  intro v z z1 hz sep data
  have g1 : 1 ≤ |Real.log τ| := ((le_max_right _ _).trans (le_max_left _ _)).trans hs
  have g2 : 4 * Ch ≤ |Real.log τ| := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
  have g3 : Ch + 1 ≤ |Real.log τ| := ((le_max_right _ _).trans (le_max_right _ _)).trans hs
  have hl : 0 < |Real.log τ| := by linarith
  have hsq : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have hRe : stackingRadius |Real.log τ| = 5 / 2 * Real.sqrt τ := stackingRadius_abs_log ht ht1
  have wts := bridgeWeight_mem v (s := |Real.log τ|) (C := Ch) (p := z) (tau := τ) hq hq1 hl g2
    fun i j => stackingPhysicalWaist_relative_error_large_s n m v q τ |Real.log τ| Ch hq.ne' ht.ne' hl (by linarith) z z1 hz i j
  obtain ⟨hR, hH, ref⟩ := ref (EF := Empty) (EH := StackBridge n m) (((le_max_left _ _).trans (le_max_left _ _)).trans hs) (bridgeWeight v q τ z) (stackAngles v z.2.1) wts
    (dist_stackAngles v sep) (fun e => e.elim) (fun e => e.elim) (noFullEnds _) (stackEnds n m)
  refine ⟨hR, fun e => e.elim, hH, ?_⟩
  intro B gap outer hB Z zc zp zq
  have sl1 := sl.2.1.trans (min_le_right _ _)
  have sl2 : Real.sqrt τ ≤ 1 / 10 := sl.1.trans (min_le_left _ _)
  have hsm : C₁ * (Real.sqrt τ * |Real.log τ|) ≤ 1 / 10 := by
    rw [le_div_iff₀ (by positivity)] at sl1
    linarith
  have ids (e : StackBridge n m) : 0 < e.1.val + 1 ∧ e.1.val + 1 < m + 2 := ⟨Nat.succ_pos _, by omega⟩
  have es (r : Bool) : |endSign r| = 1 := by cases r <;> simp [endSign]
  have hcosh (e : StackBridge n m) : stackingPhysicalWaist n m v q τ z (e.1.val + 1) e.2 * Real.cosh (stackingCutLength |Real.log τ| (bridgeWeight v q τ z e)) = 5 / 2 * Real.sqrt τ := by
    have w0 : 0 < bridgeWeight v q τ z e := lt_of_lt_of_le (by positivity) (wts e).1
    have := cosh_stackingCutLength ht w0 (by nlinarith only [(wts e).2, sl2, hsq])
    rw [← this, abs_of_neg (Real.log_neg ht ht1)]
    congr 1
    exact (mul_div_cancel₀ _ ht.ne').symm
  refine ⟨fun e r φ hφ => stackingHalfNeck_cut ht h1 (neckDN_pos (hH e)) _ (hcosh e) r (zc e r) hφ, ?_⟩
  have ref' : HasReferenceOperator χ hα1 δ C K1 Λ0 c0 N0 A' N' (B₀ * (1 + |Real.log (stackingRadius |Real.log τ|)|) ^ k) (stackingSheets hα hα1 hδ hδ1 v z τ) hR (fun e : Empty => e.elim) hH
      (noFullEnds _) (stackEnds n m) (A * |Real.log τ| ^ N) := ref
  obtain ⟨κ, G, k1, k2, k3⟩ := ref'
  refine ⟨κ, G, k1, fun i => ?_, ?_⟩
  · have h := k2 i
    exact ⟨h.above, h.le_one, h.disjoint, fun j => (h.inv_le j).trans (mul_pow_le_nat (one_le_logFactor _) ((Nat.le_ceil B₀).trans (Nat.cast_le.mpr (le_max_left _ _))) (le_max_right _ _))⟩
  intro T 𝔯 h𝔯 K r1 hsc
  have P0 : 0 ≤ Real.sqrt τ * |Real.log τ| ^ 2 := by positivity
  have P1 : Real.sqrt τ ≤ Real.sqrt τ * |Real.log τ| ^ 2 := le_mul_of_one_le_right hsq.le (one_le_pow₀ g1)
  have P2 : Real.sqrt τ * |Real.log τ| ≤ Real.sqrt τ * |Real.log τ| ^ 2 := mul_le_mul_of_nonneg_left (le_self_pow₀ g1 (by norm_num)) hsq.le
  have b1 : 0 ≤ B₁ * (25 / 7) ^ N₁ := by positivity
  have n1 : C₂ * Real.sqrt τ ≤ E * (Real.sqrt τ * |Real.log τ| ^ 2) := mul_le_mul (by simp only [E]; linarith) P1 hsq.le hE
  have n2 : C₃ * (Real.sqrt τ * |Real.log τ|) ≤ E * (Real.sqrt τ * |Real.log τ| ^ 2) := mul_le_mul (by simp only [E]; linarith) P2 (by positivity) hE
  have n3 : B₁ * (25 / 7) ^ N₁ * (Real.sqrt τ * |Real.log τ| ^ 2) ≤ E * (Real.sqrt τ * |Real.log τ| ^ 2) := mul_le_mul_of_nonneg_right (by simp only [E]; linarith) P0
  have inv : 4 * (A * |Real.log τ| ^ N) * (E * (Real.sqrt τ * |Real.log τ| ^ 2)) ≤ 1 := le_trans (le_of_eq (by ring)) small
  have pieces (i : Fin (m + 2)) (j : Fin (stackHoles n m i)) : CollarPiece (1 / 20) C₁ τ (stackAngles v z.2.1 i j)
      (stackingSheetField (m + 2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v z) (stackingPhysicalWaist n m v q τ z)
        (stackingPhysicalRadialGrowth (m + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset n m v z) |Real.log τ|) (i.val + 1)) (Z (holeEnd n m i j)) := by
    have e1 := endSheet_stackEnds_symm (n := n) (m := m) ⟨i, j⟩
    have h := zp (holeEnd n m i j)
    have e2 : endSheet ((holeEnd n m i j).1, (holeEnd n m i j).2) = i := e1
    rw [e2, physicalAngle_bridge v z (holeEnd n m i j).1] at h
    exact h
  have hadm (i : Fin (m + 2)) : (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).Admissible C Λ0 (K i) (r1 i) (B₀ * (1 + |Real.log (stackingRadius |Real.log τ|)|) ^ k) :=
      ⟨hα, hα1, hδ.le, hδ1.le, hc0, hC, hΛ0, hsc.one_le_K i, hsc.r1_pos i, hsc.r1_le i, opsmall _ hR rfl, fun j => j.elim0, fun j => j.elim0, k2 i, hsc.scale i⟩
  refine ⟨?_, ?_⟩
  swap
  · have tq : τ ≤ Real.sqrt τ := by
      have := Real.mul_self_sqrt ht.le
      have : Real.sqrt τ ≤ 1 := by linarith
      nlinarith
    refine SurfaceCharts.exists_remainder _ (by positivity) (by positivity) (fun e => e.elim) (fun e => ?_) (fun i => ?_)
    · have w0 : 0 < q ^ m / 2 := by positivity
      have aw : τ * (q ^ m / 2) ≤ stackingPhysicalWaist n m v q τ z (e.1.val + 1) e.2 := by
        have h1 := mul_le_mul_of_nonneg_left (wts e).1 ht.le
        have h2 : τ * bridgeWeight v q τ z e = stackingPhysicalWaist n m v q τ z (e.1.val + 1) e.2 := mul_div_cancel₀ _ ht.ne'
        linarith
      have a0 : 0 < stackingPhysicalWaist n m v q τ z (e.1.val + 1) e.2 := lt_of_lt_of_le (by positivity) aw
      obtain ⟨f, f0, f1, f2⟩ := half_neck_remainder_map (show 0 < α from hα) hα1.le (neckQ _ _ _ _ (hB _ (ids e) e.2).1 (outer (e.1.val + 1) e.2) _ (neckDN_pos (hH e)) (hcosh e)
        (stackFrame (stackingPhysicalAngle n m v z (e.1.val + 1) e.2) _ _)) a0 hρN.le hCN (neckDN_pos (hH e))
      have rr : ρ * τ ≤ ρN * stackingPhysicalWaist n m v q τ z (e.1.val + 1) e.2 := by
        calc ρ * τ ≤ ρN * (q ^ m / 2) * τ := mul_le_mul_of_nonneg_right (min_le_left _ _) ht.le
          _ = ρN * (τ * (q ^ m / 2)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left aw hρN.le
      refine ⟨f, f0, fun W hW => f1 W (hW.trans rr), QuadraticMap.weaken f2 rr ?_⟩
      calc 73728 * CN / stackingPhysicalWaist n m v q τ z (e.1.val + 1) e.2 ≤ 73728 * CN / (τ * (q ^ m / 2)) := div_le_div_of_nonneg_left (by positivity) (by positivity) aw
        _ = 73728 * CN / (q ^ m / 2) / τ := by rw [div_div, mul_comm τ]
        _ ≤ D / τ := div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) ht.le
    · obtain ⟨f, f0, f1, f2⟩ := sheetQ v q z hq hq1.le (by linarith) sep data i C₁ (fun k => Z (holeEnd n m i ((holeMark n m i).symm k))) (fun k => by
          have h := pieces i ((holeMark n m i).symm k)
          rw [stackAngles_holeMark, Equiv.apply_symm_apply] at h
          exact h) (fun k => zq _) (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i) (κ i) (G i) rfl rfl rfl rfl rfl (hadm i) (hsc.d_le i) (hsc.r1_inv_le i) (hsc.K_le i)
      have rr : ρ * τ ≤ ρ₂ * Real.sqrt τ := mul_le_mul (min_le_right _ _) tq ht.le hρ₂.le
      refine ⟨f, f0, fun W hW => f1 W (hW.trans rr), QuadraticMap.weaken f2 rr ?_⟩
      calc A₂ * (25 / 7) ^ N₂ / Real.sqrt τ ≤ A₂ * (25 / 7) ^ N₂ / τ := div_le_div_of_nonneg_left (by positivity) ht tq
        _ ≤ D / τ := div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) ht.le
  refine SurfaceCharts.hasGluedOperator (by positivity) (by positivity) inv (fun e => e.elim) (fun e => ?_) (fun i => ?_) (fun _ j => j.elim0) (fun i j => ?_)
    ((k3 𝔯 h𝔯 hsc (by norm_num)).elim fun e he => ⟨e, he.1, he.2.2⟩)
  · exact (neck _ _ _ _ (hB _ (ids e) e.2).1 (hB _ (ids e) e.2).2.1 (outer (e.1.val + 1) e.2) _ (neckDN_pos (hH e)) (hcosh e) _).mono n1
  · have hadm := hadm i
    refine (sheet v q z hq hq1.le (by linarith) sep data i (fun k => Z (holeEnd n m i ((holeMark n m i).symm k))) (fun k => ?_) (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i) (κ i) (G i) rfl rfl rfl rfl rfl
      hadm (hsc.d_le i) (hsc.r1_inv_le i) (hsc.K_le i)).elim fun L hL => ⟨L, hL.1.trans n3, hL.2⟩
    have h := pieces i ((holeMark n m i).symm k)
    rw [stackAngles_holeMark, Equiv.apply_symm_apply] at h
    exact h
  · refine (cut (SheetHeightData.mk (T i) _ hR α δ) rfl hRe hα hα1.le _ (fun j => j.elim0) (k2 i) j _ _ (pieces i j)).elim fun L hL => ⟨L, ?_, hL.2.trans n2⟩
    intro w x hx p q' hp hq'
    have ec : filledDoublingC (T i).d = 4 / 5 := filledDoublingC_stacking
    rw [ec] at hp hq'
    have := hL.1 w x hx p q' hp hq'
    rw [show (stackingCharts hα hα1 hδ hδ1 v z q τ χ.χ ψ B gap outer Z κ G).ZH i j = cutChart (stackingRadius |Real.log τ|) (Z (holeEnd n m i j)) by rw [hRe]; rfl]
    exact this


end SteklovLean.Realization.Assembly
