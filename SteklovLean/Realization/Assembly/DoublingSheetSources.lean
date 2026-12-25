module

public import SteklovLean.Realization.Analytic.MatchedGlued
public import SteklovLean.Realization.Assembly.DoublingFamily
public import SteklovLean.Realization.Nonlinear.HalfNeckFamilies
public import SteklovLean.Realization.Nonlinear.SheetSurfaceScale

@[expose] public section

/-! **The initial error of the doublings with `γ, b ≥ 1` on the two sheets**: an element of the source space with norm at most `A d^{-N} B`, where `B` is the bound of `q = Ω R² H` on the surface. The analogue of `genusZero_sheet_sources`; the
collars of the full centres are treated by `full_collar_members`. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace SteklovLean.Realization.Assembly
open Steklov.Realization.Nonlinear
open Steklov.Realization.Analytic Steklov.Realization.Analytic.Holder Steklov.Realization.Analytic.Neck Steklov.Realization.Analytic.Collar Steklov.Realization.Analytic.Jets Steklov.Realization.Analytic.Interface
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.StackOuter hiding planeC
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
local instance localInstance_0d2030e8_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
local notation "W" => articleAuxiliaryRadialOmegaAmbient

/-- **The full collars** have values in the bridge or in the sheet, at distance at least `2√τ` from the axis of the centre. -/
theorem full_collar_members {U V : Type} [Fintype U] [Fintype V] {d τ C sign : ℝ} {A : FiniteDoublingData (realizationCriticalParameter d) U V} (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1) {h : fullGraphs A τ d} {i : U}
    {B gap : ℝ × ℝ → ℝ} {Z : ℂ → ExteriorAmbient} (hZ : IsFullCollarChart hc hc1 h i B gap sign C Z) (hsg : |sign| = 1) (ht : 0 < τ) (hC : C * τ ≤ Real.sqrt τ / 10)
    {χ : ℝ → ℝ} (hv : (fullModel h hc hc1 i B gap χ).valid (Real.sqrt τ)) (ha : τ * A.fullWeight i * 16 ≤ Real.sqrt τ) {P M : Set ExteriorAmbient}
    (hM : fullPlace hc hc1 (A.fullPole i).val '' (fullModel h hc hc1 i B gap χ).patch (Real.sqrt τ) ⊆ P)
    {J : Type} {e : J ≃ U ⊕ V} {t θ : J → ℝ} (marks : DoublingMarks A e t θ) (ret : SheetRetained A τ e t θ (sideSheet sign) M) (hl : ∀ j, 0 < annulusRadius (realizationCriticalParameter d) (t j))
    (apart : CentresApart (5 * Real.sqrt τ) t θ fun j => annulusRadius (realizationCriticalParameter d) (t j)) {j : J} (hj : e j = .inl i) (big : 5 * Real.sqrt τ ≤ annulusRadius (realizationCriticalParameter d) (t j))
    (high : Real.artanh (realizationCriticalParameter d) + 1 ≤ t j)
    {y : ℂ} (y1 : 17 / 20 * (5 / 2 * Real.sqrt τ) ≤ ‖y‖) (y2 : ‖y‖ < 7 / 4 * (5 / 2 * Real.sqrt τ)) : 2 * Real.sqrt τ ≤ centreRadius A (.inl i) (Z y) ∧ (Z y ∈ P ∨ Z y ∈ M) := by
  have s0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  refine ⟨?_, full_collar_mem hc hc1 hZ hsg ht hC hv ha (M := P ∪ M) (hM.trans subset_union_left) marks (fun q a1 a2 a3 => .inr (ret q a1 a2 a3)) hl apart hj big high y1 y2⟩
  obtain ⟨f, Ψ, -, -, -, f4, -⟩ := hZ
  obtain ⟨p1, p2⟩ := f4 y (by linarith) y2
  have x2 : ‖y‖ - Real.sqrt τ / 10 ≤ ‖Ψ y‖ := by have := norm_sub_norm_le y (Ψ y); rw [norm_sub_rev] at this; linarith
  rw [p2]
  have k := full_centreRadius A hc hc1 i f ((Ψ y).re, (Ψ y).im)
  rw [flatRadius_complex] at k
  change _ ≤ centreRadius A (.inl i) (centrePoint A (.inl i) + fullAxesAt A hc hc1 i (flatGraph f ((Ψ y).re, (Ψ y).im)))
  rw [k]
  linarith

/-- **The initial error on the sheets of a doubling.** -/
theorem doubling_sheet_sources (γ b : ℕ) [NeZero γ] [NeZero b] (χ : ForceProfileCutoff) {ψ : ℝ → ℝ} {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {P : DoublingParameters} (hP : P.Admissible) {κ : ℝ} (hκ : 0 < κ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (N0 : ℕ) {C Λ0 c0 K1 : ℝ} (hC : 1 ≤ C) (hΛ0 : 0 ≤ Λ0) (hc0 : 0 < c0) (hK1 : 1 ≤ K1) (CZ : ℝ) :
    ∃ (E : ℝ) (N : ℕ), 0 ≤ E ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ (hd : 0 < d) (hd1 : d ≤ 1 / 2) (F : IndependentDoublingForces γ b), ‖F‖ ≤ d ^ 2 → ∀ X : DoublingData γ b P.r d, DoublingMember χ.χ α P F X →
      ∀ {η₀ : ℝ} {V : Set Phase} {flow : Phase × ℝ → Phase}, auxiliaryFlow η₀ V flow → (∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) → ∀ {ν : ExteriorAmbient → ExteriorAmbient} {H : ExteriorAmbient → ℝ},
      unitNormalOn (X.surface χ.χ α) ν → (∀ Y ∈ X.surface χ.χ α, curvatureAt (X.surface χ.χ α) (ν Y) Y (H Y)) → ∀ {B : ℝ}, 0 ≤ B →
      doublingNormLE X.A (referenceWaist γ b d) d (X.Q χ.χ α) X.R α κ δ B (fun Y => W Y * X.R Y ^ 2 * H Y) →
      ∀ (ZF : Bool → Fin γ → ℂ → ExteriorAmbient) (ZH : Bool → Fin b → ℂ → ExteriorAmbient),
        (∀ r j, IsFullCollarChart X.hu X.hu1 X.h (residue γ j) (X.B (residue γ j)) (X.gap (residue γ j)) (endSign r) CZ (ZF r j)) →
        (∀ r j, IsHalfCollarChart X.a (residue b j) (X.V (residue b j)) (X.v (residue b j)) (endSign r) CZ (ZH r j)) →
        (∀ r, CollarPieces (CZ * (Real.sqrt (referenceWaist γ b d) * |Real.log (referenceWaist γ b d)| * d⁻¹ ^ 10)) (realizationCriticalParameter d) (5 / 2 * Real.sqrt (referenceWaist γ b d)) (sheetTau (β := b) (matchedHeights X.A))
          (mixAngle (matchedFullAngles X.A) (matchedHalfAngles X.A)) (doublingOuter d (referenceWaist γ b d) X.A (sideSheet (endSign r))) (Sum.elim (ZF r) (ZH r))) → ∀ κ₀ g₀,
        let q := normalizedData (branchRadius γ b) hd F (referenceWaist γ b d)
        let G := matchedCharts hd hd1 X.hu X.hu1 F X.z X.h X.a χ.χ ψ X.B X.gap X.V X.v ZF ZH κ₀ g₀
        let T : Bool → ReferenceSheet := fun r => (matchedSheets hd hd1 F X.z r).toSheet (κ₀ r) (g₀ r)
        ∀ (hR : 0 < q.R) (𝔯 : ∀ r, FilledCylinder (filledDoublingA (T r).d) → ℝ)
          (h𝔯 : ∀ r, ∀ p ∈ sheetClosedDomain (sheetTau (T r).tF) (mixAngle (T r).θF (T r).θH) (sheetHole q.R (T r).tF), 0 ≤ 𝔯 r p) (r : Bool) {K r1 Kκ : ℝ},
          (sheetOperatorData T hR α δ c0 𝔯 h𝔯 r).Admissible C Λ0 K r1 Kκ → r1⁻¹ ≤ K1 * d⁻¹ ^ N0 → K ≤ K1 * d⁻¹ ^ N0 →
          ∃ g : (sheetOperatorData T hR α δ c0 𝔯 h𝔯 r).src.Space, ‖g‖ ≤ E * d⁻¹ ^ N * B ∧ ∀ p, filledDoublingA (T r).d < p.1 → (T r).outside q.R p →
            (sheetOperatorData T hR α δ c0 𝔯 h𝔯 r).src.toFun g (sheetJetPoint (filledDoublingA (T r).d) p) = 𝔯 r (sheetJetPoint (filledDoublingA (T r).d) p) ^ 2 * chartCurvature flow (G.X r) 1 (fun _ => 0) p := by
  have hm : 0 < forceMass χ.χ := force_mass_pos χ.smooth.continuous χ.nonneg χ.tsupport_subset χ.nonzero
  have gp := half_pos (doublingSourceGamma_pos γ b)
  obtain ⟨hr0, hK0, hL0, ⟨hδs, hδs1⟩, -⟩ := hP
  obtain ⟨L, Λ, C₁, hL, hΛ, hC₁, err⟩ := doubling_sheetError (matched_doublingFamily γ b) (δ := P.δ) (δ' := δ) (α := α) (κ := κ) (C₀ := P.C₀) hδs hδs1 hα hα1.le hδ hδ1
  obtain ⟨A₀, N, hA, main⟩ := exists_source_of_sheetError hα hα1.le (K1 := K1 + C₁) (N0 + 10) hδ hδ1 hC hΛ0 hc0 (by linarith) hL hΛ hκ
  obtain ⟨_, _, set⟩ := matched_sheet_setting γ b
  obtain ⟨_, _, win⟩ := matched_normal_window γ b one_pos one_pos
  obtain ⟨_, _, _, _, _, _, rings⟩ := matched_full_rings γ b χ.smooth χ.even χ.tsupport_subset χ.nonneg hm hK0 hα hα1
  refine ⟨A₀ * C₁, N + 10, by positivity, ?_⟩
  filter_upwards [err, set, win, rings, matched_sheet_exterior γ b, reference_weights γ b, eventually_marks γ b, eventually_matched_centres γ b,
    matched_half_edgeData γ b χ.smooth χ.even χ.tsupport_subset χ.nonneg hm hr0 hL0 hα hα1,
    waist_power gp (show 0 < min (1 / 20) (P.δ / Real.exp 5) / (|CZ| + 1) by positivity) 1 20, waist_power gp (show 0 < min (1 / 40) (1 / (10 * (|CZ| + 1))) by positivity) 0 0,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with d err set win rings ext wts marks cen edge small small' (hd2 : d < 1 / 2) hd hd1 F hF X hX η₀ V flow fl hV ν H hν hH B hB norm ZF ZH yF yH pieces κ₀ g₀ q G T hR 𝔯 h𝔯 r K r1 Kκ adm hr1 hK
  obtain ⟨-, ⟨hz, ho, dataF, dataH, hD, hg, hq, hatt, sF, sH, hRs, apart⟩, hEnds, top⟩ := hX
  set τ := referenceWaist γ b d with eτ
  have hc := X.hu
  have hc1 := X.hu1
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have s0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have di : 0 < d⁻¹ := inv_pos.mpr hd
  have di1 : 1 ≤ d⁻¹ := (one_le_inv₀ hd).mpr (by linarith)
  obtain ⟨hv, _, _, _, hp, top2, _⟩ := win F hF X.z hz
  have hcen := cen hd F hF X.z hz
  have mk := marks hd F hF X.z hz _ _ _ hcen
  obtain ⟨_, _, near, set⟩ := set F hF X.z hz
  have set := set X.h X.a hc hc1 hg hq hatt
  obtain ⟨z', hz', _, ext⟩ := ext F hF
  have ez : z' = X.z := Subtype.ext (hz'.trans hz.symm)
  rw [ez] at ext
  obtain ⟨wF, wH⟩ := wts F hF X.z hz
  have sm := small' _ hv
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
      _ ≤ Real.sqrt τ / 10 := by have := mul_le_mul_of_nonneg_left s2 s0.le; linarith
  let ε := CZ * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10)
  have hε : ε * d⁻¹ ^ 10 ≤ min (1 / 20) (P.δ / Real.exp 5) := by
    have sm1 := small _ hv
    simp only [pow_one] at sm1
    change Real.sqrt τ * ((d⁻¹ + |Real.log τ|) * d⁻¹ ^ 20) ≤ _ at sm1
    have x0 : 0 ≤ Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 20 := by positivity
    have x1 : Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 20 ≤ min (1 / 20) (P.δ / Real.exp 5) / (|CZ| + 1) := by
      refine le_trans ?_ sm1
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) s0.le
    rw [le_div_iff₀ (by positivity)] at x1
    calc ε * d⁻¹ ^ 10 = CZ * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 20) := by simp only [ε]; ring
      _ ≤ (|CZ| + 1) * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 20) := mul_le_mul_of_nonneg_right C0 x0
      _ ≤ _ := by rw [mul_comm]; exact x1
  have p10 : 1 ≤ d⁻¹ ^ 10 := one_le_pow₀ di1
  have hε1 : ε ≤ 1 / 20 := by
    rcases le_total 0 ε with h | h
    · exact (le_mul_of_one_le_right h p10).trans (hε.trans (min_le_left _ _))
    · linarith
  have hl (j) : 0 < annulusRadius (realizationCriticalParameter d) (sheetTau (β := b) (matchedHeights X.A) j) := annulusRadius_pos hc hc1 _
  have a0 : 0 ≤ Real.artanh (realizationCriticalParameter d) := Real.artanh_nonneg hc.le
  have up (j) : sheetTau (β := b) (matchedHeights X.A) j ≤ realizationCriticalHeight d + 3 := by
    rcases j with j | j
    · have := top2 (residue γ j)
      change ((X.A.fullPole (residue γ j)).val.1 : ℝ) ≤ _
      linarith
    · have := hp (residue γ ⟨0, NeZero.pos γ⟩)
      have := top2 (residue γ ⟨0, NeZero.pos γ⟩)
      change Real.artanh (realizationCriticalParameter d) ≤ _
      linarith
  have low (j) : 0 ≤ sheetTau (β := b) (matchedHeights X.A) j := by
    rcases j with j | j
    · have := hp (residue γ j)
      change 0 ≤ ((X.A.fullPole (residue γ j)).val.1 : ℝ)
      linarith
    · exact a0
  have hεl (j) : ε * annulusRadius (realizationCriticalParameter d) (sheetTau (β := b) (matchedHeights X.A) j) ≤ P.δ := by
    have a : annulusRadius (realizationCriticalParameter d) (sheetTau (β := b) (matchedHeights X.A) j) ≤ Real.exp 5 * d⁻¹ ^ 10 :=
      ((annulusRadius_le_exp hc hc1 (low j)).trans (Real.exp_le_exp.mpr (up j))).trans (critical_height_exp hd hd2)
    rcases le_total 0 ε with h | h
    · have k := hε.trans (min_le_right _ _)
      rw [le_div_iff₀ (Real.exp_pos _)] at k
      calc _ ≤ ε * (Real.exp 5 * d⁻¹ ^ 10) := mul_le_mul_of_nonneg_left a h
        _ = ε * d⁻¹ ^ 10 * Real.exp 5 := by ring
        _ ≤ _ := k
    · exact (mul_nonpos_of_nonpos_of_nonneg h (hl j).le).trans hδs.le
  have ends (r : Bool) : |endSign r| = 1 := by cases r <;> simp [endSign]
  have edge := edge F hF X.z hz X.a X.V X.v dataH hD
  have w16 {w : ℝ} (hw : w ≤ 2) : τ * w * 16 ≤ Real.sqrt τ := by nlinarith
  have hext : ∀ Y ∈ X.surface χ.χ α, 1 ≤ ‖Y‖ := fun Y hY => top.2.2.2.1.2.2.1 hY
  have E := err X.A _ ⟨⟨F, X.z, hF, hz, rfl⟩, rfl⟩ (X.Q χ.χ α) set near ext hext X.s X.R hRs hEnds (by
      rintro (j | j)
      · exact ⟨(sF j).1, (sF j).2.1⟩
      · exact (sH j).1) (sideSheet (endSign r)) (centreEquiv γ b) _ _ mk (Sum.elim (ZF r) (ZH r)) ε hε1 hεl (pieces r) (fun ret pos apart5 => by
      rintro (j | j) y ys y1 y2
      · obtain ⟨⟨VV, _⟩, eP⟩ := rings F hF X.z hz hc hc1 X.h ho (residue γ j) _ _ (dataF _)
        have hh : Real.artanh (realizationCriticalParameter d) + 1 ≤ (sheetTau (β := b) (matchedHeights X.A) (.inl j) : ℝ) := hp (residue γ j)
        have l1 : 5 * Real.sqrt τ ≤ annulusRadius (realizationCriticalParameter d) (sheetTau (β := b) (matchedHeights X.A) (.inl j)) := by
          have c2 : 1 / 2 ≤ realizationCriticalParameter d := realizationCriticalParameter_ge_half hd1
          have b0 := annulusRadius_boundary hc hc1
          have : annulusRadius (realizationCriticalParameter d) (Real.artanh (realizationCriticalParameter d)) ≤ annulusRadius (realizationCriticalParameter d) (sheetTau (β := b) (matchedHeights X.A) (.inl j)) :=
            mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg a0, abs_of_nonneg (by linarith)]; linarith)) (neckScale_pos hc hc1).le
          linarith
        exact full_collar_members (j := .inl j) hc hc1 (yF r j) (ends r) ht hCτ VV (w16 (wF (residue γ j)).2) eP.ge mk ret pos apart5 rfl l1 hh y1 y2
      · exact half_collar_members (j := .inr j) (yH r j) (ends r) ht (by linarith) hCτ (realizationCriticalParameter_ge_half hd1) hc1 (edge (residue b j)).valid (w16 (wH (residue b j)).2)
          ((X.D χ.χ α).patch_range X.a (residue b j)).ge mk ret pos apart5 rfl (ys rfl) y1 y2) _ B hB norm
  have grow {x k : ℝ} {n : ℕ} (h : x ≤ k * d⁻¹ ^ n) (h1 : 0 ≤ k) (h2 : k ≤ K1 + C₁) (h3 : n ≤ N0 + 10) : x ≤ (K1 + C₁) * d⁻¹ ^ (N0 + 10) :=
    h.trans (mul_le_mul h2 (pow_le_pow_right₀ di1 h3) (by positivity) (by linarith))
  obtain ⟨g, g1, g2⟩ := main (sheetOperatorData T hR α δ c0 𝔯 h𝔯 r) (Y := d⁻¹) (Kr := C₁ * d⁻¹ ^ 10) (B := C₁ * d⁻¹ ^ 10 * B) (X := G.X r) rfl rfl rfl adm
    (by change 1 / |d| ≤ _; rw [abs_of_pos hd, one_div]) (grow hr1 (by linarith) (by linarith) (by omega)) (grow hK (by linarith) (by linarith) (by omega)) (one_le_mul_of_one_le_of_one_le hC₁ (one_le_pow₀ di1))
    (grow le_rfl (by linarith) (by linarith) (by omega)) (by positivity) (gluedChart_periodic (doublingOuter_periodic X.A _)) fl hV hν hH hext (fun Y hY => (hRs.1 Y hY).2) E
  exact ⟨g, g1.trans_eq (by rw [pow_add]; ring), g2⟩


end SteklovLean.Realization.Assembly
