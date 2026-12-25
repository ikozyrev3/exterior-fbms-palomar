module

public import SteklovLean.Realization.Analytic.GenusZeroGlued
public import SteklovLean.Realization.Analytic.GenusZeroSheetPerturbation
public import SteklovLean.Realization.Assembly.GenusZeroFamily
public import SteklovLean.Realization.Nonlinear.HalfNeckFamilies
public import SteklovLean.Realization.Nonlinear.SheetSurfaceScale

@[expose] public section

/-! **The initial error on the two sheets of the constructed doublings of genus zero** is an element of the source space, with norm at most `A d^{-N} B`, where `B` is the bound of `q = Ω R² H` on the surface. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Collar Jets Interface
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.StackOuter hiding planeC
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
local instance localInstance_1b97f096_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
local notation "W" => articleAuxiliaryRadialOmegaAmbient

theorem genusZero_sheet_sources {b : ℕ} (hb : 1 ≤ b) [NeZero b] (χ : ForceProfileCutoff) {ψ : ℝ → ℝ} {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {P : SteklovLean.Realization.Assembly.GenusZeroParameters} (hP : P.Admissible) {κ : ℝ} (hκ : 0 < κ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (N0 : ℕ) {C Λ0 c0 K1 : ℝ} (hC : 1 ≤ C) (hΛ0 : 0 ≤ Λ0) (hc0 : 0 < c0) (hK1 : 1 ≤ K1) (CZ : ℝ) :
    ∃ (E : ℝ) (N : ℕ), 0 ≤ E ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ (hd : 0 < d) (hd1 : d ≤ 1 / 2) (X : SteklovLean.Realization.Assembly.GenusZeroData b P.r d), SteklovLean.Realization.Assembly.GenusZeroMember χ.χ α P X →
      ∀ {η₀ : ℝ} {V : Set Phase} {flow : Phase × ℝ → Phase}, auxiliaryFlow η₀ V flow → (∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) → ∀ {ν : ExteriorAmbient → ExteriorAmbient} {H : ExteriorAmbient → ℝ},
      unitNormalOn (X.surface χ.χ α) ν → (∀ Y ∈ X.surface χ.χ α, curvatureAt (X.surface χ.χ α) (ν Y) Y (H Y)) → ∀ {B : ℝ}, 0 ≤ B →
      doublingNormLE (genusZeroNativeData b d) (genusZeroWaist b d) d (X.Q χ.χ α) X.R α κ δ B (fun Y => W Y * X.R Y ^ 2 * H Y) →
      ∀ Z : Bool → Fin b → ℂ → ExteriorAmbient, (∀ r j, IsHalfCollarChart X.a (residue b j) (X.B (residue b j)) (X.v (residue b j)) (endSign r) CZ (Z r j)) →
        (∀ r, CollarPieces (CZ * (Real.sqrt (genusZeroWaist b d) * |Real.log (genusZeroWaist b d)|)) (realizationCriticalParameter d) (5 / 2 * Real.sqrt (genusZeroWaist b d)) (sheetTau (d := d) (β := b) fun j : Fin 0 => j.elim0)
          (mixAngle (fun j : Fin 0 => j.elim0) (polygonAngles b d)) (doublingOuter d (genusZeroWaist b d) (genusZeroNativeData b d) (sideSheet (endSign r))) (Sum.elim (fun j : Fin 0 => j.elim0) (Z r))) → ∀ κ₀ g₀,
        let G := genusZeroCharts hb hd hd1 X.a χ.χ ψ X.B X.v Z κ₀ g₀
        let T : Bool → ReferenceSheet := fun r => (genusZeroSheets hb hd hd1 r).toSheet (κ₀ r) (g₀ r)
        ∀ (hR : 0 < articleDoublingCutRadius (genusZeroOffsets hb) d) (𝔯 : ∀ r, FilledCylinder (filledDoublingA (T r).d) → ℝ)
          (h𝔯 : ∀ r, ∀ p ∈ sheetClosedDomain (sheetTau (T r).tF) (mixAngle (T r).θF (T r).θH) (sheetHole (articleDoublingCutRadius (genusZeroOffsets hb) d) (T r).tF), 0 ≤ 𝔯 r p) (r : Bool) {K r1 Kκ : ℝ},
          (sheetOperatorData T hR α δ c0 𝔯 h𝔯 r).Admissible C Λ0 K r1 Kκ → r1⁻¹ ≤ K1 * d⁻¹ ^ N0 → K ≤ K1 * d⁻¹ ^ N0 →
          ∃ g : (sheetOperatorData T hR α δ c0 𝔯 h𝔯 r).src.Space, ‖g‖ ≤ E * d⁻¹ ^ N * B ∧ ∀ p, filledDoublingA (T r).d < p.1 → (T r).outside (articleDoublingCutRadius (genusZeroOffsets hb) d) p →
            (sheetOperatorData T hR α δ c0 𝔯 h𝔯 r).src.toFun g (sheetJetPoint (filledDoublingA (T r).d) p) = 𝔯 r (sheetJetPoint (filledDoublingA (T r).d) p) ^ 2 * chartCurvature flow (G.X r) 1 (fun _ => 0) p := by
  have hm : 0 < forceMass χ.χ := force_mass_pos χ.smooth.continuous χ.nonneg χ.tsupport_subset χ.nonzero
  have gp := genusZeroGamma_pos b
  obtain ⟨L, Λ, C₁, hL, hΛ, hC₁, err⟩ := doubling_sheetError (genusZero_doublingFamily b) (δ := P.δ) (δ' := δ) (α := α) (κ := κ) (C₀ := P.C₀) hP.2.2.1.1 hP.2.2.1.2 hα hα1.le hδ hδ1
  obtain ⟨A, N, hA, main⟩ := exists_source_of_sheetError hα hα1.le (K1 := K1 + C₁) (N0 + 10) hδ hδ1 hC hΛ0 hc0 (by linarith) hL hΛ hκ
  obtain ⟨_, _, set⟩ := genusZero_sheet_setting b
  refine ⟨A * C₁, N + 10, by positivity, ?_⟩
  filter_upwards [err, set, genusZero_sheet_exterior b, genusZero_half_edgeData b χ.smooth χ.even χ.tsupport_subset χ.nonneg hm hP.1 hP.2.1 hα hα1,
    waist_power gp (show 0 < min (1 / 20) P.δ / (|CZ| + 1) by have := hP.2.2.1.1; positivity) 1 0, waist_power gp (show 0 < min (1 / 40) (1 / (10 * (|CZ| + 1))) by positivity) 0 0,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with d err set ext edge small small' (hd2 : d < 1 / 2) hd hd1 X hX η₀ V flow fl hV ν H hν hH B hB norm Z yH pieces κ₀ g₀ G T hR 𝔯 h𝔯 r K r1 Kκ adm hr1 hK
  obtain ⟨⟨hf, hk, hD, emb, hq, hatt, hs, hRs, apart⟩, hEnds, top⟩ := hX
  set τ := genusZeroWaist b d with eτ
  have hcc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd, by linarith⟩)
  have ht : 0 < τ := genusZeroWaist_pos b d
  have h0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have mk := genusZero_marks (d := d) (fun j : Fin 0 => j.elim0) (fun j : Fin 0 => j.elim0) (polygonAngles_coe b d)
  obtain ⟨_, near, set⟩ := set
  have set := set X.a emb hq hatt
  have sm := small' _ le_rfl
  simp only [pow_zero, mul_one] at sm
  change Real.sqrt τ ≤ _ at sm
  have s1 := sm.trans (min_le_left _ _)
  have s2 := sm.trans (min_le_right _ _)
  have C0 : CZ ≤ |CZ| + 1 := by linarith [le_abs_self CZ]
  have Cp : 0 < |CZ| + 1 := by positivity
  have sq := Real.mul_self_sqrt ht.le
  have hCτ : CZ * τ ≤ Real.sqrt τ / 10 := by
    rw [le_div_iff₀ (by positivity)] at s2
    calc CZ * τ ≤ (|CZ| + 1) * τ := mul_le_mul_of_nonneg_right C0 ht.le
      _ = Real.sqrt τ * (Real.sqrt τ * (10 * (|CZ| + 1))) / 10 := by linear_combination (-(|CZ| + 1)) * sq
      _ ≤ Real.sqrt τ / 10 := by have := mul_le_mul_of_nonneg_left s2 h0.le; linarith
  have hε : CZ * (Real.sqrt τ * |Real.log τ|) ≤ min (1 / 20) P.δ := by
    have sm1 := small _ le_rfl
    simp only [pow_one, pow_zero, mul_one] at sm1
    change Real.sqrt τ * (d⁻¹ + |Real.log τ|) ≤ _ at sm1
    have di : 0 < d⁻¹ := inv_pos.mpr hd
    have x0 : 0 ≤ Real.sqrt τ * |Real.log τ| := by positivity
    have x1 := (mul_le_mul_of_nonneg_left (show |Real.log τ| ≤ d⁻¹ + |Real.log τ| by linarith) h0.le).trans sm1
    rw [le_div_iff₀ (by positivity)] at x1
    have := mul_le_mul_of_nonneg_right C0 x0
    linarith
  have ends (r : Bool) : |endSign r| = 1 := by cases r <;> simp [endSign]
  have edge := edge X.a X.B X.v hf hk hD
  have w16 : τ * 16 ≤ Real.sqrt τ := by nlinarith
  have el : annulusRadius (realizationCriticalParameter d) (Real.artanh (realizationCriticalParameter d)) = realizationCriticalParameter d := annulusRadius_boundary hcc.1 hcc.2
  have E := err (genusZeroNativeData b d) _ ⟨rfl, rfl⟩ (X.Q χ.χ α) set near ext (fun Y hY => top.1 hY) X.s X.R hRs hEnds (by
      rintro (j | j)
      · exact j.elim0
      · exact (hs j).1) (sideSheet (endSign r)) (polygonEquiv b) _ _ mk (Sum.elim (fun j : Fin 0 => j.elim0) (Z r)) _ (hε.trans (min_le_left _ _)) (by
      rintro (j | j)
      · exact j.elim0
      · change _ * annulusRadius (realizationCriticalParameter d) (Real.artanh (realizationCriticalParameter d)) ≤ _
        rw [el]
        have dp := hP.2.2.1.1
        rcases le_total 0 (CZ * (Real.sqrt τ * |Real.log τ|)) with h | h
        · exact (mul_le_of_le_one_right h hcc.2.le).trans (hε.trans (min_le_right _ _))
        · exact (mul_nonpos_of_nonpos_of_nonneg h hcc.1.le).trans dp.le) (pieces r) (fun ret pos apart5 => by
      rintro (j | j) y ys y1 y2
      · exact j.elim0
      · exact half_collar_members (j := .inr j) (yH r j) (ends r) ht (by linarith) hCτ (realizationCriticalParameter_ge_half hd1) hcc.2 (edge (residue b j)).valid w16 ((X.D χ.χ α).patch_range X.a (residue b j)).ge mk ret pos apart5 rfl
          (ys rfl) y1 y2) _ B hB norm
  have di1 : 1 ≤ d⁻¹ := (one_le_inv₀ hd).mpr (by linarith)
  have grow {x k : ℝ} {n : ℕ} (h : x ≤ k * d⁻¹ ^ n) (h1 : 0 ≤ k) (h2 : k ≤ K1 + C₁) (h3 : n ≤ N0 + 10) : x ≤ (K1 + C₁) * d⁻¹ ^ (N0 + 10) :=
    h.trans (mul_le_mul h2 (pow_le_pow_right₀ di1 h3) (by positivity) (by linarith))
  obtain ⟨g, g1, g2⟩ := main (sheetOperatorData T hR α δ c0 𝔯 h𝔯 r) (Y := d⁻¹) (Kr := C₁ * d⁻¹ ^ 10) (B := C₁ * d⁻¹ ^ 10 * B) (X := G.X r) rfl rfl rfl adm
    (by change 1 / |d| ≤ _; rw [abs_of_pos hd, one_div]) (grow hr1 (by linarith) (by linarith) (by omega)) (grow hK (by linarith) (by linarith) (by omega)) (one_le_mul_of_one_le_of_one_le hC₁ (one_le_pow₀ di1))
    (grow le_rfl (by linarith) (by linarith) (by omega)) (by positivity) (gluedChart_periodic (doublingOuter_periodic (genusZeroNativeData b d) _)) fl hV hν hH (fun Y hY => top.1 hY) (fun Y hY => (hRs.1 Y hY).2) E
  exact ⟨g, g1.trans_eq (by rw [pow_add]; ring), g2⟩


end Steklov.Realization.Nonlinear
