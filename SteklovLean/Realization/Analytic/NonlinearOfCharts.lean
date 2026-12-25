module

public import SteklovLean.Realization.Analytic.CollarQuadraticCharts
public import SteklovLean.Realization.Analytic.GluedSurface
public import SteklovLean.Realization.Analytic.MatchedGlued
public import SteklovLean.Realization.Nonlinear.DoublingCollarCharts
public import SteklovLean.Realization.Nonlinear.MatchedNonlinear

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **lem:nonlinear for the doubling with `γ, b ≥ 1`, for given charts of the collars.** `matched_glued_nonlinear` chooses the charts after the exponent. To compare the spaces of two exponents on one surface the charts have to be fixed first. -/
noncomputable section
open scoped NNReal Topology ContDiff
open Filter
namespace Steklov.Realization.Nonlinear
open Analytic
open Holder Neck Collar Jets Set Interface Function Metric
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.StackOuter hiding planeC
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
local instance localInstance_c1508af1_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
open SteklovLean.Realization.Finite.FreeBoundary
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- The collar chart `Z` at the full centre `i` has the explicit form, is a chart of the constructed surface, and satisfies the linear and the quadratic estimate of the pieces for all exponents in `[0, 1]`. No exponent occurs here. -/
def FullCollarBoth {U W : Type} [Fintype U] [Fintype W] {d τ : ℝ} (flow : Phase × ℝ → Phase) (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1)
    {A : FiniteDoublingData (realizationCriticalParameter d) U W} (h : fullGraphs A τ d) (i : U) (B gap : ℝ × ℝ → ℝ) (sign C ρ₀ K : ℝ) (Z : ℂ → ExteriorAmbient) : Prop :=
  let c := realizationCriticalParameter d
  let R := 5 / 2 * Real.sqrt τ
  let p := (A.fullPole i).val
  let l := annulusRadius c p.1
  let θ := Real.Angle.toReal p.2
  12 ≤ l ∧ IsFullCollarGraph hc hc1 h i B gap sign C Z ∧ IsFullCollarChart hc hc1 h i B gap sign C Z ∧ FullPiece (1 / 20) (C * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10)) c p.1 θ l R Z ∧
    ChartPiece (1 / 20) (C * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10)) (Real.artanh c) c p.1 θ l R (doublingOuter d τ A (sideSheet sign)) Z ∧ ChartPieceQuadratic flow ρ₀ K (1 / 20) (Real.artanh c) c p.1 l R Z

/-- The same for the collar chart at the boundary mark `i`; in addition the chart is `C²` up to the edge. -/
def HalfCollarBoth {U W : Type} [Fintype U] [Fintype W] {d τ r₃ : ℝ} (flow : Phase × ℝ → Phase) {A : FiniteDoublingData (realizationCriticalParameter d) U W} (h : collarAtlas A τ d r₃) (i : W)
    (B : ℝ → ℝ → ℝ) (gap : ℂ → ℝ) (sign C ρ₀ K : ℝ) (Z : ℂ → ExteriorAmbient) : Prop :=
  let c := realizationCriticalParameter d
  let R := 5 / 2 * Real.sqrt τ
  let θ := Real.Angle.toReal (A.boundaryAngle i)
  IsHalfCollarGraph h i B gap sign C Z ∧ IsHalfCollarChart h i B gap sign C Z ∧ HalfPiece (1 / 20) (C * (Real.sqrt τ * |Real.log τ|)) c θ R Z ∧
    ChartPiece (1 / 20) (C * (Real.sqrt τ * |Real.log τ|)) (Real.artanh c) c (Real.artanh c) θ c R (doublingOuter d τ A (sideSheet sign)) Z ∧ ChartPieceQuadratic flow ρ₀ K (1 / 20) (Real.artanh c) c (Real.artanh c) c R Z ∧ EdgeSmooth R Z

/-- **The doublings with `γ, b ≥ 1` have collar charts with all these properties**, for every choice of the bridge data. -/
theorem matched_collar_charts {η : ℝ} {V : Set Phase} {flow : Phase × ℝ → Phase} (fl : auxiliaryFlow η V flow) (hflow : ContDiffOn ℝ ∞ flow (V ×ˢ ball (0 : ℝ) η)) (hη : 0 < η)
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) (γ b : ℕ) [NeZero γ] [NeZero b] {α₀ : ℝ} (ha : 0 < α₀) (ha1 : α₀ < 1) (Kf Kh r₃ : ℝ) :
    ∃ C₂ ρh Qh C₅ ρf Qf : ℝ, 0 < C₂ ∧ 0 < ρh ∧ 0 ≤ Qh ∧ 0 < C₅ ∧ 0 < ρf ∧ 0 ≤ Qf ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1),
      ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 → ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      let A := referenceData γ b d z
      let τ := referenceWaist γ b d
      ∀ (h : fullGraphs A τ d) (a : collarAtlas A τ d r₃) (B gap : ZMod γ → ℝ × ℝ → ℝ) (P : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ),
      (∀ i, fullMatchedData A τ d α₀ Kf i (B i) (gap i)) → (∀ j, forcedHalfData A τ d α₀ Kh j (P j) (v j)) →
      ∃ (ZF : Bool → Fin γ → ℂ → ExteriorAmbient) (ZH : Bool → Fin b → ℂ → ExteriorAmbient),
        (∀ r j, FullCollarBoth flow hc hc1 h (residue γ j) (B (residue γ j)) (gap (residue γ j)) (endSign r) C₅ ρf Qf (ZF r j)) ∧
        (∀ r j, HalfCollarBoth flow a (residue b j) (P (residue b j)) (v (residue b j)) (endSign r) C₂ ρh Qh (ZH r j)) := by
  obtain ⟨C₂, ρh, Qh, hC₂, hρh, hQh, collar⟩ := half_collar_chart_quadratic_explicit fl hflow hη hV (matched_doublingFamily γ b) (K₀ := Kh) (r₃ := r₃) ha ha1
  obtain ⟨C₅, ρf, Qf, hC₅, hρf, hQf, collarF⟩ := full_collar_chart_quadratic_explicit fl hflow hη hV γ b (K₀ := Kf) ha ha1
  refine ⟨C₂, ρh, Qh, C₅, ρf, Qf, hC₂, hρh, hQh, hC₅, hρf, hQf, ?_⟩
  filter_upwards [collar, collarF, self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds] with d collar collarF hd hd1
  have hcc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd, hd1⟩)
  refine ⟨hcc.1, hcc.2, fun F hF' z hz => ?_⟩
  intro A τ h a B gap P v dataF dataH
  have ends (r : Bool) : |endSign r| = 1 := by cases r <;> simp [endSign]
  obtain ⟨_, _, collarF⟩ := collarF F hF' z hz
  choose far ZF hZF using fun (r : Bool) (j : Fin γ) => collarF h (residue γ j) (B (residue γ j)) (gap (residue γ j)) (dataF (residue γ j)) (endSign r) (ends r)
  choose ZH hZH using fun (r : Bool) (j : Fin b) => collar _ _ ⟨⟨F, z, hF', hz, rfl⟩, rfl⟩ a (residue b j) (P (residue b j)) (v (residue b j)) (dataH (residue b j)) (endSign r) (ends r)
  exact ⟨ZF, ZH, fun r j => ⟨far r j, hZF r j⟩, hZH⟩

/-- **prop:operator and the estimate of lem:nonlinear for given collar charts.** The charts are chosen before the exponent, so the same surface in the same charts has the glued operator and the remainder map for every exponent `α` for which the
bridge data are bounded. The radii `κ`, the operators `G` and the constants depend on `α`, `δ`. The proof is that of `matched_glued_nonlinear`. -/
theorem matched_nonlinear_of_charts {η : ℝ} {V : Set Phase} {flow : Phase × ℝ → Phase} (fl : auxiliaryFlow η V flow) (hflow : ContDiffOn ℝ ∞ flow (V ×ˢ ball (0 : ℝ) η)) (hη : 0 < η)
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) (γ b : ℕ) [NeZero γ] [NeZero b] (χ : ForceProfileCutoff) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (N0 : ℕ) {C K1 Λ0 c0 : ℝ} (hC : 1 ≤ C)
    (hK1 : 1 ≤ K1) (hΛ0 : 0 ≤ Λ0) (hc0 : 0 < c0) (Kf Kh r₃ : ℝ)
    {C₂ ρh Qh C₅ ρf Qf : ℝ} (hC₂ : 0 < C₂) (hρh : 0 < ρh) (hQh : 0 ≤ Qh) (hC₅ : 0 < C₅) (hρf : 0 < ρf) (hQf : 0 ≤ Qf) :
    ∃ (E ρ D : ℝ) (p k : ℕ), 0 ≤ E ∧ 0 < ρ ∧ 0 ≤ D ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1),
      ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 → ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      let A := referenceData γ b d z
      let τ := referenceWaist γ b d
      let q := normalizedData (branchRadius γ b) hd F τ
      let ε := E * Real.sqrt τ * |Real.log τ| ^ p
      ∃ (hR : 0 < q.R) (hF : ∀ e, neckDNThreshold ≤ q.len (.inl e)) (hH : ∀ e, neckDNThreshold ≤ q.len (.inr e)),
      ∀ (h : fullGraphs A τ d) (a : collarAtlas A τ d r₃) (B gap : ZMod γ → ℝ × ℝ → ℝ) (P : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ),
      (∀ i, fullMatchedData A τ d α Kf i (B i) (gap i)) → (∀ j, forcedHalfData A τ d α Kh j (P j) (v j)) →
      ∀ (ZF : Bool → Fin γ → ℂ → ExteriorAmbient) (ZH : Bool → Fin b → ℂ → ExteriorAmbient),
        (∀ r j, FullCollarBoth flow hc hc1 h (residue γ j) (B (residue γ j)) (gap (residue γ j)) (endSign r) C₅ ρf Qf (ZF r j)) →
        (∀ r j, HalfCollarBoth flow a (residue b j) (P (residue b j)) (v (residue b j)) (endSign r) C₂ ρh Qh (ZH r j)) →
        ∃ κ G, (∀ r w, G r w = (matchedSheets hd hd1 F z r).matrix.mulVec w) ∧
          (∀ r, SheetHeightRadii (sheetTau (matchedSheets hd hd1 F z r).tF) (mixAngle (matchedSheets hd hd1 F z r).θF (matchedSheets hd hd1 F z r).θH) (sheetHole q.R (matchedSheets hd hd1 F z r).tF) (κ r) (k * (1 + |Real.log q.R|) ^ k)) ∧
          let T : Bool → ReferenceSheet := fun r => (matchedSheets hd hd1 F z r).toSheet (κ r) (G r)
          ∀ (𝔯 : ∀ r, FilledCylinder (filledDoublingA (T r).d) → ℝ)
            (h𝔯 : ∀ r, ∀ p ∈ sheetClosedDomain (sheetTau (T r).tF) (mixAngle (T r).θF (T r).θH) (sheetHole q.R (T r).tF), 0 ≤ 𝔯 r p) {K r1 : Bool → ℝ},
            IsReferenceScaleFamily T q.R C Λ0 K1 d⁻¹ N0 K r1 𝔯 →
            (matchedCharts hd hd1 hc hc1 F z h a χ.χ ψ B gap P v ZF ZH κ G).HasGluedOperator hF hH hR δ c0 𝔯 h𝔯 χ hα1.le (doublingEquiv γ) (doublingEquiv b) ε (k * q.s ^ k) ∧
            (matchedCharts hd hd1 hc hc1 F z h a χ.χ ψ B gap P v ZF ZH κ G).HasRemainder (α := α) hF hH hR δ c0 𝔯 h𝔯 flow (ρ * τ) (D / τ) := by
  have hm : 0 < forceMass χ.χ := force_mass_pos χ.smooth.continuous χ.nonneg χ.tsupport_subset χ.nonzero
  obtain ⟨A', N', k, hA', ref⟩ := normalized_reference_operator γ b χ hα hα1 hδ hδ1 N0 hC hK1 hΛ0 hc0
  obtain ⟨C₁, hC₁, neck⟩ := Jets.doubling_neck_maps γ b χ.smooth χ.even χ.tsupport_subset χ.nonneg hm hψ h0 h1 hM (show 0 < α from hα) hα1 Kf Kh
  obtain ⟨e₀, C₃, he₀, hC₃, cut⟩ := HalfPiece.exists_difference
  obtain ⟨e₁, C₄, he₁, hC₄, cutF⟩ := FullPiece.exists_difference
  obtain ⟨B₁, N₁, hB₁, sheet⟩ := reference_sheet_perturbation_map γ b hα hα1 (C₁ := max C₂ C₅) N0 k hδ.le hδ1 (hC₂.le.trans (le_max_left _ _)) hC hΛ0 hc0 hK1
  obtain ⟨_, _, win⟩ := matched_normal_window γ b one_pos one_pos
  have gp := half_pos (doublingSourceGamma_pos γ b)
  obtain ⟨ρH, CH, hρH, hCH, neckH2⟩ := half_necks_quadratic_family (matched_doublingFamily γ b) χ.smooth χ.even χ.tsupport_subset χ.nonneg hm hψ h0 h1 hM (K' := Kh) hα hα1 fl hflow hV
  obtain ⟨ρF, CF, hρF, hCF, neckF2⟩ := full_necks_quadratic γ b χ.smooth χ.even χ.tsupport_subset χ.nonneg hm hψ h0 h1 hM (K := Kf) hα hα1 fl hflow hη hV
  obtain ⟨B₂, ρs, hB₂, hρs, sheetQ⟩ := doubling_remainder_tau_family fl hflow hη hV (matched_doublingFamily γ b) hα hα1.le N0 hδ.le hδ1.le (lt_min hρh hρf) (hQh.trans (le_max_left Qh Qf)) hC hΛ0 hc0 hK1
  let ρ := min (min (ρH * (1 / 4)) (ρF * (1 / 4))) ρs
  have hρ : 0 < ρ := lt_min (lt_min (by positivity) (by positivity)) hρs
  let D := 73728 * CH / (1 / 4) + 73728 * CF / (1 / 4) + B₂
  have hD : 0 ≤ D := by positivity
  let g := max (doublingSourceGamma γ b / 2)⁻¹ 1
  have hg : 0 ≤ g := zero_le_one.trans (le_max_right _ _)
  let E := C₁ + C₃ * (C₂ + 5 / 2) + C₄ * (C₅ * g ^ 10 + 5 / 2) + B₁ * g ^ (N₁ + 21)
  have hE : 0 ≤ E := by positivity
  refine ⟨E, ρ, D, N₁ + 22, k, hE, hρ, hD, ?_⟩
  filter_upwards [neckH2, neckF2, sheetQ, eventually_marks γ b, eventually_normalized_geometry γ b (Nat.cast_nonneg (α := ℝ) k) k, ref, neck, sheet, win, eventually_matched_centres γ b, reference_weights γ b, eventually_normalized_geometry γ b le_rfl 0,
    waist_power gp (show 0 < 1 / (4 * k * E + 1) by positivity) (N₁ + 22 + k) 0,
    waist_power gp (show 0 < min (min (e₀ / C₂) (e₁ / C₅)) (1 / 10) by positivity) 1 10] with d neckH2 neckF2 sheetQ marks geo2 ref neck sheet win cen wts geo small small'
  obtain ⟨hd, ref⟩ := ref
  obtain ⟨_, hd1, sheet⟩ := sheet
  obtain ⟨_, geo⟩ := geo
  obtain ⟨_, geo2⟩ := geo2
  have hcc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd, by linarith⟩)
  refine ⟨hd, hd1, hcc.1, hcc.2, ?_⟩
  intro F hF' z hz A τ q ε
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hx : 1 ≤ d⁻¹ := (one_le_inv₀ hd).mpr (by linarith)
  have hq : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have hv := (win F hF' z hz).1
  obtain ⟨hs1, _, _, hR, hF, hH, ref⟩ := ref F hF'
  change 1 ≤ -Real.log τ at hs1
  have es : |Real.log τ| = -Real.log τ := abs_of_nonpos (by linarith)
  have hs : 1 ≤ |Real.log τ| := es ▸ hs1
  have hxs : d⁻¹ ≤ g * |Real.log τ| := by
    have e : Real.log τ = doublingVarsigma (input γ b (branchRadius γ b) d 0) / d := Real.log_exp _
    have h1 : doublingSourceGamma γ b / 2 * d⁻¹ ≤ |Real.log τ| := by
      rw [es, e, ← div_eq_mul_inv, ← neg_div]
      exact div_le_div_of_nonneg_right (le_neg_of_le_neg hv) hd.le
    calc d⁻¹ = (doublingSourceGamma γ b / 2)⁻¹ * (doublingSourceGamma γ b / 2 * d⁻¹) := (inv_mul_cancel_left₀ gp.ne' _).symm
      _ ≤ (doublingSourceGamma γ b / 2)⁻¹ * |Real.log τ| := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr gp).le
      _ ≤ g * |Real.log τ| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  obtain ⟨-, n1, n2, n3, n4⟩ := matched_error_bounds hq.le (by positivity : 0 ≤ d⁻¹) hs hg hxs hC₁ hC₂.le hC₃ hC₄ hC₅.le hB₁ N₁
  have s1 : Real.sqrt τ * (d⁻¹ + |Real.log τ|) ^ (N₁ + 22 + k) ≤ 1 / (4 * k * E + 1) := by
    have := small _ hv
    simp only [pow_zero, mul_one] at this
    exact this
  have s2 : Real.sqrt τ * ((d⁻¹ + |Real.log τ|) * d⁻¹ ^ 10) ≤ min (min (e₀ / C₂) (e₁ / C₅)) (1 / 10) := by
    have := small' _ hv
    simp only [pow_one] at this
    exact this
  have hx10 : 1 ≤ d⁻¹ ^ 10 := one_le_pow₀ hx
  have s3 : Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10 ≤ min (min (e₀ / C₂) (e₁ / C₅)) (1 / 10) := by
    refine le_trans ?_ s2
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hq.le
  have s4 : Real.sqrt τ * |Real.log τ| ≤ Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10 := le_mul_of_one_le_right (by positivity) hx10
  have hsmall : C₂ * (Real.sqrt τ * |Real.log τ|) ≤ e₀ := by
    have := (s4.trans s3).trans ((min_le_left _ _).trans (min_le_left _ _))
    rwa [le_div_iff₀ hC₂, mul_comm] at this
  have hsmallF : C₅ * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10) ≤ e₁ := by
    have := s3.trans ((min_le_left _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ hC₅, mul_comm] at this
  have hq10 : Real.sqrt τ ≤ 1 / 10 := (le_mul_of_one_le_right hq.le hs).trans ((s4.trans s3).trans (min_le_right _ _))
  have hR4 : 5 / 2 * Real.sqrt τ ≤ 1 / 4 := by linarith
  have inv : 4 * (k * q.s ^ k) * ε ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at s1
    have m1 : Real.sqrt τ * |Real.log τ| ^ (N₁ + 22 + k) ≤ Real.sqrt τ * (d⁻¹ + |Real.log τ|) ^ (N₁ + 22 + k) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (by linarith) _) hq.le
    have e : q.s = |Real.log τ| := es.symm
    rw [e]
    calc 4 * (k * |Real.log τ| ^ k) * (E * Real.sqrt τ * |Real.log τ| ^ (N₁ + 22)) = Real.sqrt τ * |Real.log τ| ^ (N₁ + 22 + k) * (4 * k * E) := by ring
      _ ≤ Real.sqrt τ * (d⁻¹ + |Real.log τ|) ^ (N₁ + 22 + k) * (4 * k * E + 1) := mul_le_mul m1 (by linarith) (by positivity) (by positivity)
      _ ≤ 1 := s1
  obtain ⟨wF, wH⟩ := wts F hF' z hz
  have hcoshF (j : Fin γ) : τ * A.fullWeight (residue γ j) * Real.cosh (q.len (.inl j)) = 5 / 2 * Real.sqrt τ := by
    have e : q.len (.inl j) = _ := normalizedData_len hd F z hz (.inl j)
    rw [e]
    have w := wF (residue γ j)
    exact cosh_stackingCutLength ht (by linarith [w.1]) (by nlinarith only [w.1, w.2, hq10, hq])
  have hcoshH (j : Fin b) : τ * A.boundaryWeight (residue b j) * Real.cosh (q.len (.inr j)) = 5 / 2 * Real.sqrt τ := by
    have e : q.len (.inr j) = _ := normalizedData_len hd F z hz (.inr j)
    rw [e]
    have w := wH (residue b j)
    exact cosh_stackingCutLength ht (by linarith [w.1]) (by nlinarith only [w.1, w.2, hq10, hq])
  refine ⟨hR, hF, hH, ?_⟩
  intro h a B gap P v dataF dataH ZF ZH goodF goodH
  have far := fun r j => (goodF r j).1
  have y2 := fun r j => (goodF r j).2.2.2.1
  have y3 := fun r j => (goodF r j).2.2.2.2.1
  have y4 := fun r j => (goodF r j).2.2.2.2.2
  have z2 := fun r j => (goodH r j).2.2.1
  have z3 := fun r j => (goodH r j).2.2.2.1
  have z4 := fun r j => (goodH r j).2.2.2.2.1
  have small10 : C₂ * (Real.sqrt τ * |Real.log τ|) ≤ max C₂ C₅ * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10) := mul_le_mul (le_max_left _ _) s4 (by positivity) (hC₂.le.trans (le_max_left _ _))
  have smallF10 : C₅ * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10) ≤ max C₂ C₅ * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have el : annulusRadius (realizationCriticalParameter d) (Real.artanh (realizationCriticalParameter d)) = realizationCriticalParameter d := annulusRadius_boundary hcc.1 hcc.2
  have hcen := cen hd F hF' z hz
  have ref' : HasReferenceOperator χ hα1 δ C K1 Λ0 c0 N0 A' N' (k * (1 + |Real.log q.R|) ^ k) (matchedSheets hd hd1 F z) hR hF hH (doublingEquiv γ) (doublingEquiv b) (k * q.s ^ k) := ref _ _ _ hcen
  obtain ⟨κ, G, g1, g2, g3⟩ := ref'
  refine ⟨κ, G, g1, g2, ?_⟩
  intro T 𝔯 h𝔯 K r1 hsc
  have hε : 0 ≤ ε := by positivity
  have hsn : 0 ≤ (k : ℝ) * q.s ^ k := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans hs1) _)
  obtain ⟨geo1, -, -⟩ := geo F hF'
  have above (j : Fin γ) : filledDoublingA d + 1 ≤ (matchedHeights A j).val := (geo1 j).trans_eq (hcen.1 j).symm
  obtain ⟨neckF, neckH⟩ := neck F hF' z hz
  refine ⟨?_, ?_⟩
  swap
  · obtain ⟨k1, k2, k3⟩ := geo2 F hF'
    have hadm (r : Bool) : (sheetOperatorData T hR α δ c0 𝔯 h𝔯 r).Admissible C Λ0 (K r) (r1 r) (k * (1 + |Real.log q.R|) ^ k) :=
      ⟨hα, hα1, hδ.le, hδ1.le, hc0, hC, hΛ0, hsc.one_le_K r, hsc.r1_pos r, hsc.r1_le r, k3, fun j => (k1 j).trans_eq (hcen.1 j).symm,
        fun j => (congrArg (· + 1) (hcen.1 j)).trans_lt (k2 j), g2 r, hsc.scale r⟩
    refine SurfaceCharts.exists_remainder _ (by positivity) (by positivity) (fun j => ?_) (fun j => ?_) (fun r => ?_)
    · have aw : τ * (1 / 4) ≤ τ * A.fullWeight (residue γ j) := mul_le_mul_of_nonneg_left (by linarith [(wF (residue γ j)).1]) ht.le
      obtain ⟨rr, kk⟩ := neck_budget (ρ := ρ) (D := D) ht (show (0 : ℝ) < 1 / 4 by norm_num) aw hρF.le hCF ((min_le_left _ _).trans (min_le_right _ _))
        ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right hB₂))
      obtain ⟨f, f0, f1, f2⟩ := full_neck_remainder_map (show 0 < α from hα) hα1.le (neckF2 F hF' z hz (residue γ j) _ _ (dataF _) (h.outer hcc.1 hcc.2 (residue γ j)) _ (neckDN_pos (hF j)) (hcoshF j)
        (fullFrame hcc.1 hcc.2 (A.fullPole (residue γ j)).val.1 (Real.Angle.toReal (A.fullPole (residue γ j)).val.2)))
        (fun x => congrArg (fun Y => annulusCylinderPosition (realizationCriticalParameter d) (A.fullPole (residue γ j)).val +
          fullFrame hcc.1 hcc.2 (A.fullPole (residue γ j)).val.1 (Real.Angle.toReal (A.fullPole (residue γ j)).val.2) Y) (neckPiece_periodic _ _ _ _ _ _ _ _ _ x))
        (lt_of_lt_of_le (mul_pos ht (by norm_num)) aw) hρF.le hCF (neckDN_pos (hF j))
      exact ⟨f, f0, fun W hW => f1 W (hW.trans rr), QuadraticMap.weaken f2 rr kk⟩
    · have aw : τ * (1 / 4) ≤ τ * A.boundaryWeight (residue b j) := mul_le_mul_of_nonneg_left (wH (residue b j)).1 ht.le
      obtain ⟨rr, kk⟩ := neck_budget (ρ := ρ) (D := D) ht (show (0 : ℝ) < 1 / 4 by norm_num) aw hρH.le hCH ((min_le_left _ _).trans (min_le_left _ _)) ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right hB₂))
      obtain ⟨f, f0, f1, f2⟩ := half_neck_remainder_map (show 0 < α from hα) hα1.le (neckH2 _ _ ⟨⟨F, z, hF', hz, rfl⟩, rfl⟩ (residue b j) _ _ (dataH _) (a.outerData (residue b j)) _ (neckDN_pos (hH j)) (hcoshH j)
        (halfFrame (realizationCriticalParameter d) (A.boundaryAngle (residue b j)))) (lt_of_lt_of_le (mul_pos ht (by norm_num)) aw) hρH.le hCH (neckDN_pos (hH j))
      exact ⟨f, f0, fun W hW => f1 W (hW.trans rr), QuadraticMap.weaken f2 rr kk⟩
    · obtain ⟨f, f0, f1, f2⟩ := sheetQ _ _ ⟨⟨F, z, hF', hz, rfl⟩, rfl⟩ (sideSheet (endSign r)) (sheetOperatorData T hR α δ c0 𝔯 h𝔯 r) (centreEquiv γ b) rfl rfl rfl rfl rfl (hadm r) (hsc.r1_inv_le r) (hsc.K_le r)
        (marks hd F hF' z hz _ _ _ hcen) (max C₂ C₅ * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10)) (Sum.elim (ZF r) (ZH r))
        (by
          rintro (j | j)
          · exact ⟨(y3 r j).overlap, fun α s z₀ D p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 => ((y3 r j).patches α s z₀ D p1 p2 p3 p4 p5 p6 p7 p8 p9 p10).mono smallF10⟩
          · change ChartPiece _ _ _ _ _ _ (annulusRadius (realizationCriticalParameter d) (Real.artanh (realizationCriticalParameter d))) _ _ _
            rw [el]
            exact ⟨(z3 r j).overlap, fun α s z₀ D p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 => ((z3 r j).patches α s z₀ D p1 p2 p3 p4 p5 p6 p7 p8 p9 p10).mono small10⟩)
        (by
          rintro (j | j)
          · exact (y4 r j).weaken (min_le_right _ _) (le_max_right _ _) hcc.1 hcc.2 (lt_of_lt_of_le (by norm_num) (far r j)) (by norm_num) (mul_pos (by norm_num) hq)
          · change ChartPieceQuadratic _ _ _ _ _ _ _ (annulusRadius (realizationCriticalParameter d) (Real.artanh (realizationCriticalParameter d))) _ _
            rw [el]
            exact (z4 r j).weaken (min_le_left _ _) (le_max_left _ _) hcc.1 hcc.2 hcc.1 (by norm_num) (mul_pos (by norm_num) hq))
      have rr : ρ * τ ≤ ρs * τ := mul_le_mul_of_nonneg_right (min_le_right _ _) ht.le
      exact ⟨f, f0, fun W hW => f1 W (hW.trans rr), QuadraticMap.weaken f2 rr (div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) ht.le)⟩
  refine SurfaceCharts.hasGluedOperator hε hsn inv (fun j => ?_) (fun j => ?_) (fun r => ?_) (fun r j => ?_) (fun r j => ?_)
    ((g3 𝔯 h𝔯 hsc (by positivity)).elim fun e he => ⟨e, he.1, he.2.2⟩)
  · exact (neckF (residue γ j) _ _ (dataF _) (h.outer hcc.1 hcc.2 (residue γ j)) _ (neckDN_pos (hF j)) (hcoshF j) _ _ (full_placement hcc.1 hcc.2 _).2).mono n1
  · exact (neckH (residue b j) _ _ (dataH _) (a.outerData (residue b j)) _ (neckDN_pos (hH j)) (hcoshH j) _).mono n1
  · refine (sheet F hF' z hz hR _ _ _ hcen κ G g2 𝔯 h𝔯 hsc r (sideSheet (endSign r)) (Sum.elim (ZF r) (ZH r)) ?_).elim fun L hL => ⟨L, hL.1.trans n4, hL.2⟩
    rintro (j | j)
    · exact ⟨(y3 r j).overlap, fun α s z₀ D p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 => ((y3 r j).patches α s z₀ D p1 p2 p3 p4 p5 p6 p7 p8 p9 p10).mono smallF10⟩
    · change ChartPiece _ _ _ _ _ _ (annulusRadius (realizationCriticalParameter d) (Real.artanh (realizationCriticalParameter d))) _ _ _
      rw [el]
      exact ⟨(z3 r j).overlap, fun α s z₀ D p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 => ((z3 r j).patches α s z₀ D p1 p2 p3 p4 p5 p6 p7 p8 p9 p10).mono small10⟩
  · have fj := far r j
    refine (cutF _ _ _ _ _ _ (by positivity) hsmallF fj (by linarith) ((y2 r j).mono (by norm_num) hR.le) (SheetHeightData.mk (T r) _ hR α δ) rfl rfl hα hα1.le _ above (g2 r) j rfl rfl).elim fun L hL =>
      ⟨L, hL.1, hL.2.trans n3⟩
  · refine (cut _ _ _ _ _ (by positivity) hsmall hR4 ((z2 r j).mono (by norm_num) hR.le) (SheetHeightData.mk (T r) _ hR α δ) rfl rfl hα hα1.le _ above (g2 r) j rfl).elim fun L hL =>
      ⟨L, hL.1, hL.2.trans n2⟩


end Steklov.Realization.Nonlinear
