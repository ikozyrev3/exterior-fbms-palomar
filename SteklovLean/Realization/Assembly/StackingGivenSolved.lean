module

public import SteklovLean.Realization.Analytic.DoublingImmersed
public import SteklovLean.Realization.Assembly.DoublingGlobal
public import SteklovLean.Realization.Assembly.GlobalSolution
public import SteklovLean.Realization.Assembly.StackFamily
public import SteklovLean.Realization.Assembly.StackingCuts
public import SteklovLean.Realization.Assembly.StackingGivenNonlinear
public import SteklovLean.Realization.Assembly.StackingNeckCharts
public import SteklovLean.Realization.Assembly.StackingSheetSources
public import SteklovLean.Realization.Nonlinear.StackingLemma

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # The projected equation on a stacking with given charts and scale functions

`stacking_member_solved` chooses the charts of the collars and the scale functions. Here they are given, and the operator of the solved equation is part of the conclusion. -/


noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace SteklovLean.Realization.Assembly
open Steklov.Realization.Nonlinear
open Steklov.Realization.Analytic Steklov.Realization.Analytic.Holder Steklov.Realization.Analytic.Neck Steklov.Realization.Analytic.Collar Steklov.Realization.Analytic.Jets Steklov.Realization.Analytic.Interface
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite.StackOuter hiding planeC
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
local instance localInstance_737edaa1_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
local notation "W₀" => articleAuxiliaryRadialOmegaAmbient
local notation "T₀" => Real.artanh (4 / 5 : ℝ)
private abbrev Plane := ℝ × ℝ

section solve
variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ c0 : ℝ} {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ}
  {h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p} {χ : ForceProfileCutoff} {hα1 : (α : ℝ) ≤ 1}
  {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β}

/-- `solve_curvature_total` with the operator: the differences `D` of the solved equation are those of the operator with the inverse of norm at most `2 b`. -/
theorem solve_curvature_operator (G : SurfaceCharts EF EH I T) {flow : Phase × ℝ → Phase} {ε b r K ρ : ℝ} (hb : 0 ≤ b) (hK : 0 ≤ K)
    {C Λ0 : ℝ} {K' r1 Kκ : I → ℝ} (adm : ∀ i, (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).Admissible C Λ0 (K' i) (r1 i) (Kκ i))
    (h : G.HasCurvatureMap hF hH hR δ c0 𝔯 h𝔯 χ hα1 eF eH flow ε b r K) (hρ : 0 ≤ ρ) (hr : ρ ≤ r) (sm : 8 * b * K * ρ ≤ 1) {Y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH} (hY : G.ReadsInitial flow Y) (nY : 4 * b * ‖Y‖ ≤ ρ) :
    ∃ D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯, D.Reads hα1 G ∧
      D.HasIsomorphism χ hα1 eF eH ε b ∧ (∀ x, ∃ y, D.IsGluedImage eF eH χ hα1 x y) ∧
      ∃! x : BrokenHeights hF hH T hR α δ, ‖x‖ ≤ ρ ∧ G.Projected flow hF hH hR δ χ hα1 𝔯 x ∧ ∃ y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH, D.IsGluedImage eF eH χ hα1 x y ∧ y.2.2 = 0 := by
  obtain ⟨D, 𝒜, N, f, sD, rd, im, inv, rN, jN, eN, f0, q, -⟩ := h
  have cB := completeSpace_brokenData SF SH T hR α δ c0 𝔯 h𝔯
  have cA : CompleteSpace (BrokenHeights hF hH T hR α δ) := (completeSpace_congr (e := 𝒜.toEquiv) 𝒜.isUniformEmbedding).mpr cB
  obtain ⟨x, ⟨nx, ex⟩, un⟩ := quadratic_solve 𝒜 (by positivity : 0 ≤ 2 * b) hK inv f0 q hρ hr (by linarith) (by linarith : 2 * (2 * b) * ‖Y‖ ≤ ρ)
  have e : N x = Y := (eN x).trans ex
  have r1 : G.ReadsCurvature hF hH hR δ c0 𝔯 h𝔯 χ hα1 flow x Y := Eq.mp (congrArg (fun q => G.ReadsCurvature hF hH hR δ c0 𝔯 h𝔯 χ hα1 flow x q) e) (rN x (nx.trans hr))
  have j1 : (𝒜 x).2.2 = 0 := (jN x (nx.trans hr)).symm.trans ((congrArg (fun q => q.2.2) e).trans hY.jumps)
  refine ⟨D, rd, ⟨sD, 𝒜, im, inv⟩, fun x => ⟨𝒜 x, (im x _).mpr rfl⟩, x, ⟨nx, projected_of_reads G r1 hY, 𝒜 x, (im x _).mpr rfl, j1⟩, fun x' hx' => ?_⟩
  obtain ⟨h1, h2, y', h3, h4⟩ := hx'
  have e' : 𝒜 x' = y' := (im x' y').mp h3
  have j2 : (N x').2.2 = 0 := (jN x' (h1.trans hr)).trans ((congrArg (fun q => q.2.2) e').trans h4)
  exact un x' ⟨h1, (eN x').symm.trans (reads_of_projected G adm (rN x' (h1.trans hr)) hY h2 j2)⟩
end solve

/-- `scale_pos_outside` for all constants of the scale functions. -/
theorem scale_pos_outside_general {I : Type} {T : I → ReferenceSheet} {R C Λ0 K1 X : ℝ} (hR : 0 < R) (hC : 0 < C) {N0 : ℕ} {K r1 : I → ℝ} {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ}
    (fam : IsReferenceScaleFamily T R C Λ0 K1 X N0 K r1 𝔯) (i : I) (q : ℝ × ℝ) (hq : (T i).outside R q) : 0 < 𝔯 i (sheetJetPoint (filledDoublingA (T i).d) q) := by
  refine (fam.scale i).pos (T i).pole.le (T i).le_half hC (by linarith [fam.one_le_K i]) (fun j => (SheetHeightData.mk (T i) R hR 1 0).hole_pos j) fun j => ?_
  rw [centreDist_sheetJetPoint _ _ hq.1]
  exact (hq.2 j).le

/-- **The solved equation on a stacking with the charts `Z`**, for all scale functions with the constants `Cs`, `Λs`, `K1`, `N0`: the operator with its inverse, the remainder, the exact free boundary, the exterior and the solution, all for the same differences `Df`. -/
def stackingGivenSolved (gamma B m : ℕ) (v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i + 1) → Real.Angle) (W : Plane → Plane) (q τ : ℝ) (y : StackingNormalizedHeightInput (stackingPhaseCountExcess gamma B) m)
    (V : (i : ℕ) → Fin (stackingHeightSourceCount (stackingPhaseCountExcess gamma B) i) → ℝ → ℝ → ℝ) (O : (i : ℕ) → Fin (stackingHeightSourceCount (stackingPhaseCountExcess gamma B) i) → ℝ → Plane → ℝ)
    (Z : StackBridge (stackingPhaseCountExcess gamma B) m × Bool → ℂ → ExteriorAmbient)
    (flow : Phase × ℝ → Phase) (χ : ForceProfileCutoff) (ψ : ℝ → ℝ) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (c0 Cs Λs K1 : ℝ) (N0 : ℕ) (ε s r K C : ℝ) (N l : ℕ) : Prop :=
  let n := stackingPhaseCountExcess gamma B
  let h := stackingPhysicalRadialGrowth (m + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset n m v y) |Real.log τ|
  let gap : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℂ → ℝ := fun i j => stackGap W (m + 2) (stackingPhysicalAngle n m v y) (stackingPhysicalWaist n m v q τ y) h i j
  ∃ (hR : 0 < stackingRadius |Real.log τ|) (hF : ∀ e : Empty, neckDNThreshold ≤ (e.elim : ℝ)) (hH : ∀ e : StackBridge n m, neckDNThreshold ≤ stackingCutLength |Real.log τ| (bridgeWeight v q τ y e)),
    StackingCutsMeet v y q τ χ.χ ψ V gap O Z ∧ ∃ κ G,
      (∀ i, SheetHeightRadii (sheetTau (stackingSheets hα hα1 hδ hδ1 v y τ i).tF) (mixAngle (stackingSheets hα hα1 hδ hδ1 v y τ i).θF (stackingSheets hα hα1 hδ hδ1 v y τ i).θH)
        (sheetHole (stackingRadius |Real.log τ|) (stackingSheets hα hα1 hδ hδ1 v y τ i).tF) (κ i) (l * (1 + |Real.log (stackingRadius |Real.log τ|)|) ^ l)) ∧
      let T : Fin (m + 2) → ReferenceSheet := fun i => (stackingSheets hα hα1 hδ hδ1 v y τ i).toSheet (κ i) (G i)
      let G₀ := stackingCharts hα hα1 hδ hδ1 v y q τ χ.χ ψ V gap O Z κ G
      G₀.IsExterior (fun e => e.elim) (fun e => stackingCutLength |Real.log τ| (bridgeWeight v q τ y e)) (stackingRadius |Real.log τ|) ∧
      (∀ x : BrokenHeights hF hH T hR α δ, ‖x‖ ≤ C * |Real.log τ| ^ N * τ ^ 2 → G₀.HasFreeBoundary hF hH hR δ flow x) ∧
      ∀ (𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ) (h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole (stackingRadius |Real.log τ|) (T i).tF), 0 ≤ 𝔯 i p) (K' r1 : Fin (m + 2) → ℝ),
        IsReferenceScaleFamily T (stackingRadius |Real.log τ|) Cs Λs K1 (25 / 7) N0 K' r1 𝔯 →
        G₀.HasRemainder (α := α) hF hH hR δ c0 𝔯 h𝔯 flow r K ∧
        ∃ D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯, D.Reads hα1.le G₀ ∧
          D.HasIsomorphism χ hα1.le (noFullEnds _) (stackEnds n m) ε s ∧
          ∃ x : BrokenHeights hF hH T hR α δ, IsGlobalSolution G₀ flow hF hH hR (noFullEnds _) (stackEnds n m) χ hα1.le D (C * |Real.log τ| ^ N * τ ^ 2) x

/-- **prop:projected at fixed force on every stacking of the family, for given charts of the collars and given scale functions.** -/
theorem stacking_given_solved {η : ℝ} {U : Set Phase} {flow : Phase × ℝ → Phase} (fl : auxiliaryFlow η U flow) (hflow : ContDiffOn ℝ ∞ flow (U ×ˢ ball (0 : ℝ) η)) (hη : 0 < η)
    (hU : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ U) (gamma B m : ℕ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {c0 : ℝ} (hc0 : 0 < c0)
    (v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i + 1) → Real.Angle) (P : StackingParameters (stackingPhaseCountExcess gamma B) m) (hP : P.Admissible) (χ : ForceProfileCutoff) (hχ : χ.χ = P.χ)
    {C₁ ρ₁ K₁ Cs Λs K1 : ℝ} (N0 : ℕ) (hC₁ : 0 < C₁) (hρ₁ : 0 < ρ₁) (hK₁ : 0 ≤ K₁) (hCs : 1 ≤ Cs) (hΛs : 0 ≤ Λs) (hK1 : 1 ≤ K1) :
    ∃ (E A ρ D C : ℝ) (N N' l : ℕ), (0 ≤ E ∧ 0 ≤ A) ∧ 0 < ρ ∧ 0 ≤ D ∧ 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ f y V O sc R, StackingMember gamma B m v α P τ f y V O sc R →
      let n := stackingPhaseCountExcess gamma B
      let h := stackingPhysicalRadialGrowth (m + 2) (fun r => P.q ^ (r - 1)) (stackingPhysicalHeightOffset n m v y) |Real.log τ|
      let gap : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℂ → ℝ := fun i j => stackGap P.W (m + 2) (stackingPhysicalAngle n m v y) (stackingPhysicalWaist n m v P.q τ y) h i j
      ∀ Z : StackBridge n m × Bool → ℂ → ExteriorAmbient, IsStackingChartFamily v y P.q τ (2 * C₁) V gap O Z →
        (∀ x : StackBridge n m × Bool, CollarPiece (1 / 20) C₁ τ (stackingPhysicalAngle n m v y (x.1.1.val + 1) x.1.2).toReal
          (stackingSheetField (m + 2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v y) (stackingPhysicalWaist n m v P.q τ y) h ((endSheet x).val + 1)) (Z x) ∧ EdgeSmooth (5 / 2 * Real.sqrt τ) (Z x)) →
        (∀ x, ChartPieceQuadratic flow ρ₁ K₁ (1 / 20) T₀ (4 / 5) T₀ (4 / 5) (5 / 2 * Real.sqrt τ) (Z x)) →
        (∀ i, 0 < i ∧ i < m + 2 → ∀ j, plateauEdge τ (V i j) (gap i j)) →
        stackingGivenSolved gamma B m v P.W P.q τ y V O Z flow χ ψ hα hα1 hδ hδ1 c0 Cs Λs K1 N0 (E * (Real.sqrt τ * |Real.log τ| ^ 2)) (A * |Real.log τ| ^ N) (ρ * τ) (D / τ) C N' l := by
  let n := stackingPhaseCountExcess gamma B
  obtain ⟨_, _, _, κ', Cg, _, _, _, hκ', hCg, geo⟩ := stacking_member_geometry (gamma := gamma) (B := B) (m := m) (v := v) hP hα hα1 hδ1
  have hP' := hP
  obtain ⟨⟨hq, hq1⟩, hr, ⟨hδs, hδs1⟩, hW, hr₀, hA, -, hCh, hd, -, -⟩ := hP'
  obtain ⟨E, A, ρ, D, N, l, hE, hA', hρ, hD, main⟩ := stacking_given_nonlinear fl hflow hη hU n m χ hψ h0 h1 hM hα hα1 hδ hδ1 N0 hCs hK1 hΛs hc0 (Ch := P.C) hq hq1 hd (A₀ := P.A) hr₀ hC₁ hρ₁ hK₁
  obtain ⟨ρ', hρ', free⟩ := stacking_freeBoundary fl hflow hη hU n m χ hψ h0 h1 hM hα hα1 hδ hδ1 (A₁ := P.A₁) (CZ := 2 * C₁) (C₁ := C₁) (C₀ := P.K) hq hq1 hCh hd hA hr₀ hδs hδs1 hW
  obtain ⟨E₁, hE₁, half⟩ := stacking_half_sources gamma B m χ hψ h0 h1 hM hα hα1 hW (Ch := P.C) (d := P.d) (A := P.A) (A₁ := P.A₁) (δ := P.δ) (K := P.K) hq hq1 hCh hd hr₀ hκ' hδ hδ1
  obtain ⟨E₂, hE₂, sheet⟩ := stacking_sheet_sources gamma B m χ hψ h0 h1 hM hα hα1 hW (Ch := P.C) (d := P.d) (A := P.A) (A₁ := P.A₁) (δ := P.δ) (K := P.K) hq hq1 hCh hd hA hr₀ hδs hδs1 hκ' hδ hδ1 N0 hCs hΛs hc0 hK1 (2 * C₁) C₁
  obtain ⟨m₀, hm₀, cuts⟩ := stacking_cutsControlled gamma B m χ hψ h0 h1 hM hα hα1 hW (Ch := P.C) (d := P.d) (A := P.A) (A₁ := P.A₁) (δ := P.δ) (K := P.K) hq hq1 hCh hd hA hr₀ hδ hδ1 (2 * C₁) C₁ (by positivity) hC₁.le
  obtain ⟨e₀, R₀, c, he₀, hR₀, hc, H₀⟩ := globalCutConstants hm₀
  let E₃ := (E₁ + E₂) * Cg
  have hE₃ : 0 ≤ E₃ := by positivity
  obtain ⟨C, ε, hC, hε, radii⟩ := log_radii (A := A) (D := D) (E := E₃) (ρ := min ρ ρ') hA' hD hE₃ (lt_min hρ hρ') N 6
  obtain ⟨μ, hμ, edge⟩ := stacking_edgeCharts n m χ hψ h0 h1 hM hα hα1 hδ hδ1 hq hq1 hCh hd (A := P.A) (A₁ := P.A₁) (CZ := 2 * C₁) (C₁ := C₁) hA hr₀ hW
  refine ⟨E, A, min ρ ρ', D, C, N, N + 6, l, ⟨hE, hA'⟩, lt_min hρ hρ', hD, hC, ?_⟩
  have lt : Tendsto (fun τ : ℝ => |Real.log τ|) (𝓝[>] 0) atTop := tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  filter_upwards [edge, main, free, half, sheet, cuts e₀ R₀ he₀ hR₀, geo, eventually_root_log_power (1 / ε) (N + (N + 6)), eventually_root_log_power (1 / (min (η / 2) (c * (5 / 2)) / C)) (N + 6), lt.eventually (eventually_operator_small (Nat.cast_nonneg (α := ℝ) l) l),
    lt.eventually_ge_atTop (max 1 P.C), self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)]
    with τ edge main free half sheet cuts geo sm1 sm2 opsmall hlog (ht : 0 < τ) (ht1 : τ < 1) f y V O sc R hX n' h gap Z z1 z3 zq z4
  have hs1 : 1 ≤ |Real.log τ| := (le_max_left _ _).trans hlog
  have hy1 : y.1 = 1 / |Real.log τ| := congrArg Prod.fst hX.1
  obtain ⟨-, -, hcase, hRe, -, hsmall⟩ := id hX
  rw [← hχ] at hcase
  obtain ⟨⟨hY, sep, data⟩, VV, TT, PP, hsc, hRs⟩ := id hcase
  obtain ⟨hR, hF, hH, main⟩ := main v y hy1 hY.le sep data
  have br : IsStackingBridgesGiven v y P.q τ P.A P.r₀ α V gap O := by
    intro i hi j
    obtain ⟨⟨-, inner, -⟩, g₁, g₂, G₁, G₂⟩ := TT i (Finset.mem_Ioo.mpr hi) j
    refine ⟨inner, z4 i hi j, fun sign hsg => ?_⟩
    rcases eq_or_eq_neg_of_abs_eq hsg with rfl | rfl
    · refine ⟨g₂, ?_⟩
      have : stackSide i 1 = i + 1 := by unfold stackSide; norm_num
      rw [this]; exact G₂
    · refine ⟨g₁, ?_⟩
      have : stackSide i (-1) = i := by unfold stackSide; norm_num
      rw [this]; exact G₁
  obtain ⟨z2, κ, G, g1, g2, op⟩ := main V gap O br Z z1 (fun x => (z3 x).1) zq
  let S := caseSurface gamma B m v χ.χ P.W P.q τ y V O
  have ext : ∀ Y ∈ S, 1 ≤ ‖Y‖ := fun Y hY => PP.2.2.2.1 hY
  have low (hr1 : C * |Real.log τ| ^ (N + 6) * τ ^ 2 ≤ min ρ ρ' * τ) : C * |Real.log τ| ^ (N + 6) * τ ^ 2 ≤ ρ' * τ := hr1.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ht.le)
  have s1 : Real.sqrt τ ≤ 1 := Real.sqrt_le_one.mpr ht1.le
  have s2 : Real.sqrt τ * |Real.log τ| ^ (N + (N + 6)) ≤ ε := by
    rwa [one_div, inv_mul_le_iff₀ hε, mul_one] at sm1
  have s3 : Real.sqrt τ * |Real.log τ| ^ (N + 6) ≤ min (η / 2) (c * (5 / 2)) / C := by
    rwa [one_div, inv_mul_le_iff₀ (by positivity), mul_one] at sm2
  have rb := (radii |Real.log τ| τ hs1 ht s1 s2 0 (by positivity)).1
  have ed := edge v y hy1 hY sep data hH V O VV TT ext Z z1 z3 κ G
  refine ⟨hR, hF, hH, z2, κ, G, g2, ⟨fun e => e.elim, fun e p hp => ext _ ((ed.neckH e p hp).into.self_of_nhdsWithin hp), fun i p h1 h2 => ext _ ((ed.sheet i p h1 h2).into.self_of_nhdsWithin h1)⟩,
    fun x hx => free v y hy1 hY sep data hR hF hH V O VV TT ext ⟨sc, R, hsc, hRs, hRe⟩ Z z1 z3 κ G (fun i j => (g2 i).le_one j) x (hx.trans (low rb)), fun 𝔯 h𝔯 K r1 fam => ?_⟩
  obtain ⟨o1, o2⟩ := op 𝔯 h𝔯 fam
  let T : Fin (m + 2) → ReferenceSheet := fun i => (stackingSheets hα hα1 hδ hδ1 v y τ i).toSheet (κ i) (G i)
  have adm (i : Fin (m + 2)) : (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).Admissible Cs Λs (K i) (r1 i) (l * (1 + |Real.log (stackingRadius |Real.log τ|)|) ^ l) :=
    ⟨hα, hα1, hδ.le, hδ1.le, hc0, hCs, hΛs, fam.one_le_K i, fam.r1_pos i, fam.r1_le i, opsmall _ hR rfl, fun j => j.elim0, fun j => j.elim0, g2 i, fam.scale i⟩
  -- the curvature, changed off the surface so that both conformal factors give the same function
  have eS : caseSurface gamma B m v P.χ P.W P.q τ y V O = S := by simp only [S]; rw [hχ]
  obtain ⟨-, -, -, -, cur, err⟩ := geo f y V O sc R hX
  rw [eS] at cur err
  obtain ⟨ν, hν, -⟩ := PP.2.2.2.2.2.1
  obtain ⟨H, hH0⟩ := cur ν
  let H' : ExteriorAmbient → ℝ := fun Y => Ω Y / W₀ Y * H Y
  have W0 (Y : ExteriorAmbient) : W₀ Y ≠ 0 := (Real.exp_pos _).ne'
  have hH' : ∀ Y ∈ S, curvatureAt S (ν Y) Y (H' Y) := fun Y hY => by
    have e : H' Y = H Y := by
      change Ω Y / W₀ Y * H Y = _
      rw [(omega_eventuallyEq (ext Y hY)).eq_of_nhds, div_self (W0 Y), one_mul]
    rw [e]; exact hH0 Y hY
  have eH : (fun Y => W₀ Y * R Y ^ 2 * H' Y) = fun Y => Ω Y * R Y ^ 2 * H Y := funext fun Y => by
    change W₀ Y * R Y ^ 2 * (Ω Y / W₀ Y * H Y) = _
    have := W0 Y
    field_simp
  let b := Cg * (τ ^ 2 * |Real.log τ| ^ 6)
  have hb : 0 ≤ b := by positivity
  have norm : caseNormLE gamma B m v χ.χ P.W P.q τ y V O R α κ' δ b (fun Y => W₀ Y * R Y ^ 2 * H' Y) := by
    rw [eH, hχ]; exact err ν H hν hH0
  let B' := (E₁ + E₂) * b
  have u1 : E₁ * b ≤ B' := mul_le_mul_of_nonneg_right (by linarith) hb
  have u2 : E₂ * b ≤ B' := mul_le_mul_of_nonneg_right (by linarith) hb
  obtain ⟨Y, hY0, nY⟩ := exists_initial_data (hR := hR) (α := α) (δ := δ) (c0 := c0) (h𝔯 := h𝔯) (SF := fun e : Empty => (e.elim : ℝ)) (SH := fun e => stackingCutLength |Real.log τ| (bridgeWeight v P.q τ y e))
    (stackingCharts hα hα1 hδ hδ1 v y P.q τ χ.χ ψ V gap O Z κ G) (flow := flow) (B := B') (by positivity) (fun e => e.elim)
    (fun e => (half v y V O sc R hy1 hcase hH ext fl hU hν hH' hb norm Z κ G e).imp fun g h => ⟨h.1, h.2.trans u1⟩)
    (fun i => (sheet v y V O sc R hy1 hcase hRe hH ext fl hU hν hH' hb norm Z z1 z3 κ G hR 𝔯 h𝔯 i (adm i) (fam.r1_inv_le i) (fam.K_le i)).imp fun g h => ⟨h.1.trans u2, h.2⟩)
  have nY' : ‖Y‖ ≤ E₃ * |Real.log τ| ^ 6 * τ ^ 2 := nY.trans (le_of_eq (by simp only [B', b, E₃]; ring))
  obtain ⟨r1', r2', r3'⟩ := radii |Real.log τ| τ hs1 ht s1 s2 ‖Y‖ nY'
  have cm := SurfaceCharts.exists_curvature_map _ (mul_pos (lt_min hρ hρ') ht) o1 (o2.weaken (mul_le_mul_of_nonneg_right (min_le_left _ _) ht.le))
  have rem := o2.weaken (mul_le_mul_of_nonneg_right (min_le_left ρ ρ') ht.le)
  obtain ⟨Df, rd, iso, tot, sol⟩ := solve_curvature_operator _ (by positivity) (by positivity) adm cm (by positivity) r1' r2' hY0 r3'
  obtain ⟨q1, q2⟩ := radius_small hC ht (abs_nonneg _) s1 s3 hη
  rw [← stackingRadius_abs_log ht ht1] at q2
  refine ⟨rem, Df, rd, iso, ?_⟩
  exact global_solution H₀ fl hflow hU rd hα (cuts v y V O sc R hy1 hcase hH ext Z z1 z3 κ G (fun i => (g2 i).above)) (fun i => (g2 i).above) (fun i => (g2 i).le_one) (scale_pos_outside_general hR (one_pos.trans_le hCs) fam) q1 q2 tot sol


end SteklovLean.Realization.Assembly
