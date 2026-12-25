module

public import SteklovLean.Realization.Analytic.MatchedOperator
public import SteklovLean.Realization.Analytic.NonlinearOfCharts
public import SteklovLean.Realization.Assembly.DoublingOperator
public import SteklovLean.Realization.Assembly.DoublingProjected
public import SteklovLean.Realization.Assembly.DoublingSheetSources
public import SteklovLean.Realization.Assembly.DoublingSources

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **The projected equation on a doubling with given charts of the collars.** The proof of `doubling_member_projected` with the charts and the scale functions given in advance: the operator, the remainder, the initial error and the radius
of the ball. With them the equation has exactly one solution in the ball. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace Steklov.Realization.Nonlinear
open SteklovLean.Realization.Assembly
open Steklov.Realization.Analytic Steklov.Realization.Analytic.Holder Steklov.Realization.Analytic.Neck Steklov.Realization.Analytic.Collar Steklov.Realization.Analytic.Jets Steklov.Realization.Analytic.Interface
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.StackOuter hiding planeC
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
local instance localInstance_fb08948a_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
local notation "W" => articleAuxiliaryRadialOmegaAmbient


/-- The collars of one sheet as a family of pieces. -/
theorem collarPieces_of_both {γ b : ℕ} [NeZero γ] [NeZero b] {d r₃ C₂ C₅ ρh Qh ρf Qf : ℝ} {flow : Phase × ℝ → Phase} {hc : 0 < realizationCriticalParameter d} {hc1 : realizationCriticalParameter d < 1} {z : AdmissibleCriticalDoublingCoordinates γ b d}
    (hC₂ : 0 < C₂) (ht : 0 ≤ referenceWaist γ b d) (hs : 1 ≤ |Real.log (referenceWaist γ b d)|) (hx : 1 ≤ d⁻¹) (far : ∀ i, Real.artanh (realizationCriticalParameter d) + 1 ≤ ((referenceData γ b d z).fullPole i).val.1)
    {h : fullGraphs (referenceData γ b d z) (referenceWaist γ b d) d} {a : collarAtlas (referenceData γ b d z) (referenceWaist γ b d) d r₃} {B gap : ZMod γ → ℝ × ℝ → ℝ} {P : ZMod b → ℝ → ℝ → ℝ} {v : ZMod b → ℂ → ℝ}
    {ZF : Bool → Fin γ → ℂ → ExteriorAmbient} {ZH : Bool → Fin b → ℂ → ExteriorAmbient}
    (goodF : ∀ r j, FullCollarBoth flow hc hc1 h (residue γ j) (B (residue γ j)) (gap (residue γ j)) (endSign r) C₅ ρf Qf (ZF r j))
    (goodH : ∀ r j, HalfCollarBoth flow a (residue b j) (P (residue b j)) (v (residue b j)) (endSign r) C₂ ρh Qh (ZH r j)) (r : Bool) :
    CollarPieces (max C₂ C₅ * (Real.sqrt (referenceWaist γ b d) * |Real.log (referenceWaist γ b d)| * d⁻¹ ^ 10)) (realizationCriticalParameter d) (5 / 2 * Real.sqrt (referenceWaist γ b d)) (sheetTau (β := b) (matchedHeights (referenceData γ b d z)))
      (mixAngle (matchedFullAngles (referenceData γ b d z)) (matchedHalfAngles (referenceData γ b d z))) (doublingOuter d (referenceWaist γ b d) (referenceData γ b d z) (sideSheet (endSign r))) (Sum.elim (ZF r) (ZH r)) := by
  have hq := Real.sqrt_nonneg (referenceWaist γ b d)
  have x10 : 1 ≤ d⁻¹ ^ 10 := one_le_pow₀ hx
  have s4 : Real.sqrt (referenceWaist γ b d) * |Real.log (referenceWaist γ b d)| ≤ Real.sqrt (referenceWaist γ b d) * |Real.log (referenceWaist γ b d)| * d⁻¹ ^ 10 := le_mul_of_one_le_right (by positivity) x10
  have small10 : C₂ * (Real.sqrt (referenceWaist γ b d) * |Real.log (referenceWaist γ b d)|) ≤ max C₂ C₅ * (Real.sqrt (referenceWaist γ b d) * |Real.log (referenceWaist γ b d)| * d⁻¹ ^ 10) :=
    mul_le_mul (le_max_left _ _) s4 (by positivity) (hC₂.le.trans (le_max_left _ _))
  have smallF10 : C₅ * (Real.sqrt (referenceWaist γ b d) * |Real.log (referenceWaist γ b d)| * d⁻¹ ^ 10) ≤ max C₂ C₅ * (Real.sqrt (referenceWaist γ b d) * |Real.log (referenceWaist γ b d)| * d⁻¹ ^ 10) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have el : annulusRadius (realizationCriticalParameter d) (Real.artanh (realizationCriticalParameter d)) = realizationCriticalParameter d := annulusRadius_boundary hc hc1
  rintro (j | j)
  · have y3 := (goodF r j).2.2.2.2.1
    exact ⟨⟨y3.overlap, fun α s z₀ D p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 => (y3.patches α s z₀ D p1 p2 p3 p4 p5 p6 p7 p8 p9 p10).mono smallF10⟩, .inr (far (residue γ j))⟩
  · have z3 := (goodH r j).2.2.2.1
    refine ⟨?_, .inl ⟨rfl, (goodH r j).2.2.1.1, (goodH r j).2.2.2.2.2⟩⟩
    change ChartPiece _ _ _ _ _ _ (annulusRadius (realizationCriticalParameter d) (Real.artanh (realizationCriticalParameter d))) _ _ _
    rw [el]
    exact ⟨z3.overlap, fun α s z₀ D p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 => (z3.patches α s z₀ D p1 p2 p3 p4 p5 p6 p7 p8 p9 p10).mono small10⟩

/-- **The analysis of one doubling in given charts.** `C₂ … Qf` are the constants of the charts of the collars, `C K1 Λ0 N0` those of the scale functions. -/
theorem doubling_of_charts {η : ℝ} {V : Set Phase} {flow : Phase × ℝ → Phase} (fl : auxiliaryFlow η V flow) (hflow : ContDiffOn ℝ ∞ flow (V ×ˢ ball (0 : ℝ) η)) (hη : 0 < η)
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) (γ b : ℕ) [NeZero γ] [NeZero b] (χ : ForceProfileCutoff) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {P : DoublingParameters} (hP : P.Admissible) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (N0 : ℕ) {C K1 Λ0 c0 : ℝ} (hC : 1 ≤ C) (hK1 : 1 ≤ K1) (hΛ0 : 0 ≤ Λ0) (hc0 : 0 < c0) {C₂ ρh Qh C₅ ρf Qf : ℝ} (hC₂ : 0 < C₂) (hρh : 0 < ρh) (hQh : 0 ≤ Qh) (hC₅ : 0 < C₅) (hρf : 0 < ρf) (hQf : 0 ≤ Qf) :
    ∃ (E ρ D Cs : ℝ) (p N k : ℕ), 0 ≤ E ∧ 0 < ρ ∧ 0 ≤ D ∧ 0 < Cs ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ (hd : 0 < d) (hd1 : d ≤ 1 / 2), ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 → ∀ X : DoublingData γ b P.r d, DoublingMember χ.χ α P F X →
      let τ := referenceWaist γ b d
      let q := normalizedData (branchRadius γ b) hd F τ
      ∃ (hR : 0 < q.R) (hF : ∀ e, neckDNThreshold ≤ q.len (.inl e)) (hH : ∀ e, neckDNThreshold ≤ q.len (.inr e)),
      ∀ (ZF : Bool → Fin γ → ℂ → ExteriorAmbient) (ZH : Bool → Fin b → ℂ → ExteriorAmbient),
        (∀ r j, FullCollarBoth flow X.hu X.hu1 X.h (residue γ j) (X.B (residue γ j)) (X.gap (residue γ j)) (endSign r) C₅ ρf Qf (ZF r j)) →
        (∀ r j, HalfCollarBoth flow X.a (residue b j) (X.V (residue b j)) (X.v (residue b j)) (endSign r) C₂ ρh Qh (ZH r j)) →
        ∃ κ G, (∀ r w, G r w = (matchedSheets hd hd1 F X.z r).matrix.mulVec w) ∧
          (∀ r, SheetHeightRadii (sheetTau (matchedSheets hd hd1 F X.z r).tF) (mixAngle (matchedSheets hd hd1 F X.z r).θF (matchedSheets hd hd1 F X.z r).θH) (sheetHole q.R (matchedSheets hd hd1 F X.z r).tF) (κ r) (k * (1 + |Real.log q.R|) ^ k)) ∧
          let T : Bool → ReferenceSheet := fun r => (matchedSheets hd hd1 F X.z r).toSheet (κ r) (G r)
          ∀ (𝔯 : ∀ r, FilledCylinder (filledDoublingA (T r).d) → ℝ)
            (h𝔯 : ∀ r, ∀ p ∈ sheetClosedDomain (sheetTau (T r).tF) (mixAngle (T r).θF (T r).θH) (sheetHole q.R (T r).tF), 0 ≤ 𝔯 r p) {K r1 : Bool → ℝ},
            IsReferenceScaleFamily T q.R C Λ0 K1 d⁻¹ N0 K r1 𝔯 →
            let G₀ := matchedCharts hd hd1 X.hu X.hu1 F X.z X.h X.a χ.χ ψ X.B X.gap X.V X.v ZF ZH κ G
            let R := Cs * |Real.log τ| ^ N * τ ^ 2
            G₀.HasGluedOperator hF hH hR δ c0 𝔯 h𝔯 χ hα1.le (doublingEquiv γ) (doublingEquiv b) (E * Real.sqrt τ * |Real.log τ| ^ p) (k * |Real.log τ| ^ k) ∧ G₀.HasRemainder (α := α) hF hH hR δ c0 𝔯 h𝔯 flow (ρ * τ) (D / τ) ∧
            (∀ r, (sheetOperatorData T hR α δ c0 𝔯 h𝔯 r).Admissible C Λ0 (K r) (r1 r) (k * (1 + |Real.log q.R|) ^ k)) ∧
            (∃ Y : BrokenData T hR α δ c0 𝔯 h𝔯 (fun e => q.len (.inl e)) (fun e => q.len (.inr e)), G₀.ReadsInitial flow Y ∧ 4 * (k * |Real.log τ| ^ k) * ‖Y‖ ≤ R) ∧
            R ≤ ρ * τ ∧ 8 * (k * |Real.log τ| ^ k) * (D / τ) * R ≤ 1 := by
  have hm : 0 < forceMass χ.χ := force_mass_pos χ.smooth.continuous χ.nonneg χ.tsupport_subset χ.nonzero
  have gp := half_pos (doublingSourceGamma_pos γ b)
  obtain ⟨_, _, κ', Cg, _, _, hκ', hCg, geo⟩ := doubling_member_geometry γ b hP (profile_cutoff χ) hα hα1 hδ1
  have hP' := hP
  obtain ⟨hr, hKf, hKh, ⟨hδs, hδs1⟩, _⟩ := hP'
  obtain ⟨E, ρ, D, p, k, hE, hρ, hD, main⟩ := matched_nonlinear_of_charts fl hflow hη hV γ b χ hψ h0 h1 hM hα hα1 hδ hδ1 N0 hC hK1 hΛ0 hc0 P.K P.L P.r hC₂ hρh hQh hC₅ hρf hQf
  obtain ⟨c₁, hc₁, half⟩ := doubling_half_sources γ b χ hψ h0 h1 hM hα hα1 hP hκ' δ
  obtain ⟨c₂, hc₂, full⟩ := doubling_full_sources γ b χ hψ h0 h1 hM hα hα1 hP hκ' δ
  obtain ⟨E₂, N₂, hE₂, sheet⟩ := doubling_sheet_sources γ b χ (ψ := ψ) hα hα1 hP hκ' hδ.le hδ1.le N0 hC hΛ0 hc0 hK1 (max C₂ C₅)
  obtain ⟨_, _, win⟩ := matched_normal_window γ b one_pos one_pos
  have large : ∀ᶠ t : ℝ in 𝓝[>] 0, 1 ≤ |Real.log t| := (tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).eventually_ge_atTop 1
  let g := max (doublingSourceGamma γ b / 2)⁻¹ 1
  have hg : 1 ≤ g := le_max_right _ _
  let E₃ := (c₁ + c₂ + E₂) * g ^ N₂ * Cg
  have hE₃ : 0 ≤ E₃ := by positivity
  obtain ⟨Cs, ε, hCs, hε, radii⟩ := log_radii (A := k) (D := D) (E := E₃) (ρ := ρ) (Nat.cast_nonneg k) hD hE₃ hρ k (N₂ + 23)
  refine ⟨E, ρ, D, Cs, p, k + (N₂ + 23), k, hE, hρ, hD, hCs, ?_⟩
  filter_upwards [geo, main, half, full, sheet, eventually_matched_centres γ b, eventually_normalized_geometry γ b (Nat.cast_nonneg (α := ℝ) k) k, win,
    waist_eventually_small gp one_pos, waist_power gp hε (k + (k + (N₂ + 23))) 0, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), waist_eventually gp large]
    with d geo main half full sheet cen geo2 win sm1 sm2 (hd2 : d < 1 / 2) lg
  obtain ⟨hd, hd1, _, _, main⟩ := main
  refine ⟨hd, hd1, ?_⟩
  intro F hF X hX
  obtain ⟨_, geo2⟩ := geo2
  have mem := hX
  obtain ⟨-, ⟨hz, ho, dataF, dataH, hD', hg', hq, hatt, sF, sH, hRs, apart⟩, hEnds, top⟩ := mem
  have hv := (win F hF X.z hz).1
  obtain ⟨hR, hNF, hNH, main⟩ := main F hF X.z hz
  set τ := referenceWaist γ b d with eτ
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have di : 0 < d⁻¹ := inv_pos.mpr hd
  have di1 : 1 ≤ d⁻¹ := (one_le_inv₀ hd).mpr (by linarith)
  have hs1 : 1 ≤ |Real.log τ| := lg _ hv
  have hxs : d⁻¹ ≤ (doublingSourceGamma γ b / 2)⁻¹ * |Real.log τ| := (waist_log_lower gp hd hv).2.trans_eq (div_eq_inv_mul _ _)
  have hxg : d⁻¹ ≤ g * |Real.log τ| := hxs.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  obtain ⟨-, -, -, -, cur, err⟩ := geo F hF X hX
  have ext : ∀ Y ∈ X.surface χ.χ α, 1 ≤ ‖Y‖ := fun Y hY => top.2.2.2.1.2.2.1 hY
  obtain ⟨ν, hν, -⟩ := top.2.2.2.2.2.2.2.2.2
  obtain ⟨H, hH0⟩ := cur ν
  -- the curvature, changed off the surface so that both conformal factors give the same function
  let H' : ExteriorAmbient → ℝ := fun Y => Ω Y / W Y * H Y
  have W0 (Y : ExteriorAmbient) : W Y ≠ 0 := (Real.exp_pos _).ne'
  have hH' : ∀ Y ∈ X.surface χ.χ α, curvatureAt (X.surface χ.χ α) (ν Y) Y (H' Y) := fun Y hY => by
    have e : H' Y = H Y := by
      change Ω Y / W Y * H Y = _
      rw [(omega_eventuallyEq (ext Y hY)).eq_of_nhds, div_self (W0 Y), one_mul]
    rw [e]; exact hH0 Y hY
  have eH : (fun Y => W Y * X.R Y ^ 2 * H' Y) = fun Y => Ω Y * X.R Y ^ 2 * H Y := funext fun Y => by
    change W Y * X.R Y ^ 2 * (Ω Y / W Y * H Y) = _
    have := W0 Y
    field_simp
  let B := Cg * (τ ^ 2 * |Real.log τ| ^ 23)
  have hB : 0 ≤ B := by positivity
  have norm : doublingNormLE X.A τ d (X.Q χ.χ α) X.R α κ' δ B (fun Y => W Y * X.R Y ^ 2 * H' Y) := by
    rw [eH]; exact err ν H hν hH0
  refine ⟨hR, hNF, hNH, ?_⟩
  intro ZF ZH goodF goodH
  have z1 := fun r j => (goodF r j).2.2.1.mono ht.le (le_max_right C₂ C₅)
  have z2 := fun r j => (goodH r j).2.1.mono ht.le (le_max_left C₂ C₅)
  have z3 := collarPieces_of_both hC₂ ht.le hs1 di1 ((win F hF X.z hz).2.2.2.2.1) goodF goodH
  obtain ⟨κ, G, g1, g2, op⟩ := main X.h X.a X.B X.gap X.V X.v dataF dataH ZF ZH goodF goodH
  have hcen := cen hd F hF X.z hz
  refine ⟨κ, G, g1, g2, ?_⟩
  intro T 𝔯 h𝔯 K r1 fam
  obtain ⟨o1, o2⟩ := op 𝔯 h𝔯 fam
  let q := normalizedData (branchRadius γ b) hd F τ
  obtain ⟨k1, k2, k3⟩ := geo2 F hF
  have adm (r : Bool) : (sheetOperatorData T hR α δ c0 𝔯 h𝔯 r).Admissible C Λ0 (K r) (r1 r) (k * (1 + |Real.log q.R|) ^ k) :=
    ⟨hα, hα1, hδ.le, hδ1.le, hc0, hC, hΛ0, fam.one_le_K r, fam.r1_pos r, fam.r1_le r, k3, fun j => (k1 j).trans_eq (hcen.1 j).symm,
      fun j => (congrArg (· + 1) (hcen.1 j)).trans_lt (k2 j), g2 r, fam.scale r⟩
  let B' := (c₁ + c₂ + E₂) * d⁻¹ ^ N₂ * B
  have x1 : 1 ≤ d⁻¹ ^ N₂ := one_le_pow₀ di1
  have up {c : ℝ} (c0 : 0 ≤ c) (hc : c ≤ c₁ + c₂ + E₂) : c * d⁻¹ ^ N₂ * B ≤ B' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) hB
  have up' {c : ℝ} (c0 : 0 ≤ c) (hc : c ≤ c₁ + c₂ + E₂) : c * B ≤ B' := (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right c0 x1) hB).trans (up c0 hc)
  obtain ⟨Y, hY, nY⟩ := exists_initial_data (hR := hR) (α := α) (δ := δ) (c0 := c0) (h𝔯 := h𝔯) (SF := fun e => q.len (.inl e)) (SH := fun e => q.len (.inr e))
    (matchedCharts hd hd1 X.hu X.hu1 F X.z X.h X.a χ.χ ψ X.B X.gap X.V X.v ZF ZH κ G) (flow := flow) (B := B') (by positivity)
    (fun j => (full hd hd1 F hF X hX hNF fl hV hν hH' hB norm ZF ZH κ G j).imp fun g h => ⟨h.1, h.2.trans (up' hc₂ (by linarith))⟩)
    (fun j => (half hd hd1 F hF X hX hNH fl hV hν hH' hB norm ZF ZH κ G j).imp fun g h => ⟨h.1, h.2.trans (up' hc₁ (by linarith))⟩)
    (fun r => (sheet hd hd1 F hF X hX fl hV hν hH' hB norm ZF ZH z1 z2 z3 κ G hR 𝔯 h𝔯 r (adm r) (fam.r1_inv_le r) (fam.K_le r)).imp fun g h => ⟨h.1.trans (up hE₂ (by linarith)), h.2⟩)
  have nY' : ‖Y‖ ≤ E₃ * |Real.log τ| ^ (N₂ + 23) * τ ^ 2 := by
    refine nY.trans ?_
    calc B' ≤ (c₁ + c₂ + E₂) * (g * |Real.log τ|) ^ N₂ * B := by simp only [B']; gcongr
      _ = _ := by simp only [B, E₃]; ring
  have s2 : Real.sqrt τ * |Real.log τ| ^ (k + (k + (N₂ + 23))) ≤ ε := by
    have := sm2 _ hv
    simp only [pow_zero, mul_one] at this
    refine le_trans ?_ this
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (by change |Real.log τ| ≤ d⁻¹ + |Real.log τ|; linarith) _) (Real.sqrt_nonneg _)
  obtain ⟨r1', r2', r3'⟩ := radii |Real.log τ| τ hs1 ht (sm1 _ hv) s2 ‖Y‖ nY'
  have es : q.s = |Real.log τ| := by
    change -Real.log τ = _
    refine (abs_of_nonpos ?_).symm
    have : τ ≤ 1 := by
      have a := sm1 _ hv
      have b := Real.mul_self_sqrt ht.le
      have c := Real.sqrt_nonneg τ
      change Real.sqrt τ ≤ 1 at a
      nlinarith
    exact Real.log_nonpos ht.le this
  rw [es] at o1
  exact ⟨o1, o2, adm, ⟨Y, hY, r3'⟩, r1', r2'⟩


end Steklov.Realization.Nonlinear
