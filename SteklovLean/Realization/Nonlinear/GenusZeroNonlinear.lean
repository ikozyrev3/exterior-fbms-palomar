module

public import SteklovLean.Realization.Analytic.GenusZeroGlued
public import SteklovLean.Realization.Analytic.GenusZeroOperator
public import SteklovLean.Realization.Analytic.GenusZeroSheetPerturbation
public import SteklovLean.Realization.Analytic.GluedSurface
public import SteklovLean.Realization.Nonlinear.CollarPieces
public import SteklovLean.Realization.Nonlinear.DoublingCollarCharts
public import SteklovLean.Realization.Nonlinear.MatchedNonlinear
public import SteklovLean.Realization.Nonlinear.ReflectedHeight

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **lem:nonlinear for the doubling with genus zero, the estimate.** The proofs follow `genusZero_glued_operator` and `genusZero_operator` of the full development. -/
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
local instance localInstance_585abc1f_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
open SteklovLean.Realization.Finite.FreeBoundary
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- **lem:nonlinear, the estimate for the doubling with genus zero**, together with prop:operator in the same charts. -/
theorem genusZero_glued_nonlinear {b : ℕ} {η : ℝ} {V : Set Phase} {flow : Phase × ℝ → Phase} (fl : auxiliaryFlow η V flow) (hflow : ContDiffOn ℝ ∞ flow (V ×ˢ ball (0 : ℝ) η)) (hη : 0 < η)
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) (χ : ForceProfileCutoff) (hb : 1 ≤ b) [NeZero b] {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (N0 : ℕ) {C K1 Λ0 c0 : ℝ} (hC : 1 ≤ C)
    (hK1 : 1 ≤ K1) (hΛ0 : 0 ≤ Λ0) (hc0 : 0 < c0) (K₀ r₃ : ℝ) :
    ∃ (E A CZ ρ D A₁ : ℝ) (p N N₁ : ℕ), 0 ≤ E ∧ 0 ≤ A ∧ 0 < ρ ∧ 0 ≤ D ∧ 0 ≤ A₁ ∧ 0 ≤ CZ ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hR : 0 < articleDoublingCutRadius (genusZeroOffsets hb) d)
      (hF : ∀ e, neckDNThreshold ≤ articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inl e))
      (hH : ∀ e, neckDNThreshold ≤ articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inr e)),
      let τ := genusZeroWaist b d
      let ε := E * Real.sqrt τ * d⁻¹ ^ p
      ∀ (h : collarAtlas (genusZeroNativeData b d) τ d r₃) (B : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ), (∀ i, forcedHalfData (genusZeroNativeData b d) τ d α K₀ i (B i) (v i)) →
      ∃ Z : Bool → Fin b → ℂ → ExteriorAmbient, (∀ r j, IsHalfCollarChart h (residue b j) (B (residue b j)) (v (residue b j)) (endSign r) CZ (Z r j)) ∧
        (∀ r, CollarPieces (CZ * (Real.sqrt τ * |Real.log τ|)) (realizationCriticalParameter d) (5 / 2 * Real.sqrt τ) (sheetTau (d := d) (β := b) fun j : Fin 0 => j.elim0) (mixAngle (fun j : Fin 0 => j.elim0) (polygonAngles b d))
          (doublingOuter d τ (genusZeroNativeData b d) (sideSheet (endSign r))) (Sum.elim (fun j : Fin 0 => j.elim0) (Z r))) ∧
        (∀ r j, IsCanonicalCollar h (residue b j) (B (residue b j)) (v (residue b j)) (endSign r) (Z r j)) ∧
        (∀ j r, ∀ φ : ℝ, |φ| ≤ Real.pi / 2 → halfFrame (realizationCriticalParameter d) ((genusZeroNativeData b d).boundaryAngle (residue b j))
          (doublingHalfNeck h χ.χ ψ (articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inr j)) (residue b j) (B (residue b j)) (v (residue b j))
            (endSign r * articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inr j), φ)) = cutChart (5 / 2 * Real.sqrt τ) (Z r j) (0, φ)) ∧
        ∃ κ G, (∀ r w, G r w = (genusZeroSheets hb hd hd1 r).matrix.mulVec w) ∧ (∀ r j, κ r j ≤ 1) ∧
          (∀ r j, sheetHole (articleDoublingCutRadius (genusZeroOffsets hb) d) ((genusZeroSheets hb hd hd1 r).toSheet (κ r) (G r)).tF j < κ r j) ∧
          let T : Bool → ReferenceSheet := fun r => (genusZeroSheets hb hd hd1 r).toSheet (κ r) (G r)
          ∀ (𝔯 : ∀ r, FilledCylinder (filledDoublingA (T r).d) → ℝ)
            (h𝔯 : ∀ r, ∀ p ∈ sheetClosedDomain (sheetTau (T r).tF) (mixAngle (T r).θF (T r).θH) (sheetHole (articleDoublingCutRadius (genusZeroOffsets hb) d) (T r).tF), 0 ≤ 𝔯 r p) {K r1 : Bool → ℝ},
            IsReferenceScaleFamily T (articleDoublingCutRadius (genusZeroOffsets hb) d) C Λ0 K1 d⁻¹ N0 K r1 𝔯 →
            (genusZeroCharts hb hd hd1 h χ.χ ψ B v Z κ G).HasGluedOperator hF hH hR δ c0 𝔯 h𝔯 χ hα1.le (doublingEquiv 0) (doublingEquiv b) ε
              (A * articleDoublingReferenceLogScale (genusZeroOffsets hb) d ^ N) ∧
            (genusZeroCharts hb hd hd1 h χ.χ ψ B v Z κ G).HasRemainder (α := α) hF hH hR δ c0 𝔯 h𝔯 flow (ρ * τ) (D / τ) ∧
            (∀ r, ∃ Kκ : ℝ, (sheetOperatorData T hR α δ c0 𝔯 h𝔯 r).Admissible C Λ0 (K r) (r1 r) Kκ) ∧
            HasReflections χ hα1.le δ c0 T hR hF hH (doublingEquiv 0) (doublingEquiv b) (genusZero_isBrokenReflection hb hd hd1 (fun j : Fin 0 => j.elim0) (fun j : Fin 0 => j.elim0) (polygonAngles b d) (polygonAngles_coe b d) _ κ G) 𝔯 h𝔯
              (A * articleDoublingReferenceLogScale (genusZeroOffsets hb) d ^ N * (neckOperatorConstant χ + A₁ * d⁻¹ ^ N₁ + 7)) := by
  have hm : 0 < forceMass χ.χ := force_mass_pos χ.smooth.continuous χ.nonneg χ.tsupport_subset χ.nonzero
  obtain ⟨A, B₀, N, n, A', N', hA, hB₀, hA', ref⟩ := genusZero_reference_reflect χ hb hα hα1 hδ hδ1 N0 hC hK1 hΛ0 hc0
  obtain ⟨C₁, hC₁, neck⟩ := Jets.genusZero_neck_maps b χ.smooth χ.even χ.tsupport_subset χ.nonneg hm hψ h0 h1 hM (show 0 < α from hα) hα1 K₀
  obtain ⟨C₂, ρh, Qh, hC₂, hρh, hQh, collar⟩ := half_collar_chart_quadratic_family fl hflow hη hV (genusZero_doublingFamily b) (K₀ := K₀) (r₃ := r₃) hα hα1
  obtain ⟨e₀, C₃, he₀, hC₃, cut⟩ := HalfPiece.exists_difference
  let k : ℕ := max ⌈B₀⌉₊ n
  obtain ⟨B₁, N₁, hB₁, sheet⟩ := genusZero_reference_perturbation_map hb hα hα1 (C₁ := C₂) N0 k hδ.le hδ1 hC₂.le hC hΛ0 hc0 hK1
  have gp := genusZeroGamma_pos b
  obtain ⟨ρH, CH, hρH, hCH, neckH2⟩ := half_necks_quadratic_family (genusZero_doublingFamily b) χ.smooth χ.even χ.tsupport_subset χ.nonneg hm hψ h0 h1 hM (K' := K₀) hα hα1 fl hflow hV
  obtain ⟨B₂, ρs, hB₂, hρs, sheetQ⟩ := doubling_remainder_tau_family fl hflow hη hV (genusZero_doublingFamily b) hα hα1.le N0 hδ.le hδ1.le hρh hQh hC hΛ0 hc0 hK1
  let ρ := min (ρH * 1) ρs
  have hρ : 0 < ρ := lt_min (by positivity) hρs
  let D := 73728 * CH / 1 + B₂
  have hD : 0 ≤ D := by positivity
  let E := C₁ + C₃ * (C₂ * genusZeroGamma b + 5 / 2) + B₁ * genusZeroGamma b
  have hE : 0 ≤ E := by positivity
  refine ⟨E, A, C₂, ρ, D, A', N₁ + 22, N, N', hE, hA, hρ, hD, hA', hC₂.le, ?_⟩
  filter_upwards [neckH2, sheetQ, (articleDoublingReferenceLogScale_tendsto_atTop (genusZeroOffsets hb)).eventually (eventually_operator_small (Nat.cast_nonneg (α := ℝ) k) k), ref, neck, collar, sheet, waist_power gp (show 0 < 1 / (4 * (A * genusZeroGamma b ^ N) * E + 1) by positivity) 0 (N₁ + 22 + N),
    waist_power gp (show 0 < min (e₀ / (C₂ * genusZeroGamma b + 1)) (1 / 10) by positivity) 0 1] with d neckH2 sheetQ small3 ref neck collar sheet small small'
  obtain ⟨hd, hd1, hR, hF, hH, ref⟩ := ref
  obtain ⟨_, _, sheet⟩ := sheet
  refine ⟨hd, hd1, hR, hF, hH, ?_⟩
  intro τ ε h B v hdata
  have ht : 0 < τ := genusZeroWaist_pos b d
  have hx : 1 ≤ d⁻¹ := (one_le_inv₀ hd).mpr (by linarith)
  have hlog : |Real.log τ| = genusZeroGamma b * d⁻¹ := abs_log_genusZeroWaist b hd
  have hq : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  obtain ⟨-, n1, n2, n3⟩ := genusZero_error_bounds hq.le hx gp.le hC₁ hC₂.le hC₃ hB₁ N₁
  rw [← hlog] at n2 n3
  have s1 : Real.sqrt τ * d⁻¹ ^ (N₁ + 22 + N) ≤ 1 / (4 * (A * genusZeroGamma b ^ N) * E + 1) := by
    have := small _ le_rfl
    simp only [pow_zero, one_mul] at this
    exact this
  have s2 : Real.sqrt τ * d⁻¹ ≤ min (e₀ / (C₂ * genusZeroGamma b + 1)) (1 / 10) := by
    have := small' _ le_rfl
    simp only [pow_zero, one_mul, pow_one] at this
    exact this
  have hsmall : C₂ * (Real.sqrt τ * |Real.log τ|) ≤ e₀ := by
    have := s2.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this
    rw [hlog]
    nlinarith only [this, show 0 ≤ Real.sqrt τ * d⁻¹ by positivity]
  have hR4 : 5 / 2 * Real.sqrt τ ≤ 1 / 4 := by
    have a1 := s2.trans (min_le_right _ _)
    have a2 := mul_le_mul_of_nonneg_left hx hq.le
    linarith
  have hscale : articleDoublingReferenceLogScale (genusZeroOffsets hb) d = genusZeroGamma b * d⁻¹ := by
    change -Real.log (genusZeroWaist b d) = _
    unfold genusZeroWaist
    rw [Real.log_exp]
    ring
  have inv : 4 * (A * articleDoublingReferenceLogScale (genusZeroOffsets hb) d ^ N) * ε ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at s1
    rw [hscale]
    calc 4 * (A * (genusZeroGamma b * d⁻¹) ^ N) * (E * Real.sqrt τ * d⁻¹ ^ (N₁ + 22)) = Real.sqrt τ * d⁻¹ ^ (N₁ + 22 + N) * (4 * (A * genusZeroGamma b ^ N) * E) := by ring
      _ ≤ Real.sqrt τ * d⁻¹ ^ (N₁ + 22 + N) * (4 * (A * genusZeroGamma b ^ N) * E + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ 1 := s1
  have hcosh (j : Fin b) : τ * (genusZeroNativeData b d).boundaryWeight (residue b j) *
      Real.cosh (articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inr j)) = 5 / 2 * Real.sqrt τ := by
    rw [articleDoublingReferenceNeckLength_eq_source (genusZeroOffsets hb) (genusZeroWaists b) (.inr j) ht]
    change τ * 1 * Real.cosh (Real.arcosh (5 / 2 * Real.sqrt τ / (τ * 1))) = _
    have sq := Real.mul_self_sqrt ht.le
    rw [mul_one, Real.cosh_arcosh, mul_div_cancel₀ _ ht.ne']
    rw [le_div_iff₀ ht]
    nlinarith only [sq, hR4, hq]
  have es (r : Bool) : |endSign r| = 1 := by cases r <;> simp [endSign]
  choose Z z1 z2 z3 z4 z5 z6 using fun (r : Bool) (j : Fin b) => collar _ _ ⟨rfl, rfl⟩ h (residue b j) (B (residue b j)) (v (residue b j)) (hdata (residue b j)) (endSign r) (es r)
  have hc1 := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd, by linarith⟩)
  have pieces : ∀ r, CollarPieces (C₂ * (Real.sqrt τ * |Real.log τ|)) (realizationCriticalParameter d) (5 / 2 * Real.sqrt τ) (sheetTau (d := d) (β := b) fun j : Fin 0 => j.elim0) (mixAngle (fun j : Fin 0 => j.elim0) (polygonAngles b d))
      (doublingOuter d τ (genusZeroNativeData b d) (sideSheet (endSign r))) (Sum.elim (fun j : Fin 0 => j.elim0) (Z r)) := by
    rintro r (j | j)
    · exact j.elim0
    · refine ⟨?_, .inl ⟨rfl, (z2 r j).1, z5 r j⟩⟩
      change ChartPiece _ _ _ _ _ _ (annulusRadius (realizationCriticalParameter d) (Real.artanh (realizationCriticalParameter d))) _ _ _
      rw [annulusRadius_boundary hc1.1 hc1.2]
      exact z3 r j
  refine ⟨Z, z1, pieces, z6, fun j r φ hφ => doublingHalfNeck_cut ht h h1 (neckDN_pos (hH j)) _ _ _ (hcosh j) r (z1 r j) hφ, ?_⟩
  have ref' := ref (fun j : Fin 0 => j.elim0) (fun j : Fin 0 => j.elim0) (polygonAngles b d) (polygonAngles_coe b d)
  obtain ⟨κ, G, g1, g2, g3⟩ := ref'
  refine ⟨κ, G, g1, fun r => (g2 r).le_one, fun r => (g2 r).above, ?_⟩
  intro T 𝔯 h𝔯 K r1 hs
  have hk : B₀ * (1 + |Real.log (articleDoublingCutRadius (genusZeroOffsets hb) d)|) ^ n ≤ k * (1 + |Real.log (articleDoublingCutRadius (genusZeroOffsets hb) d)|) ^ k :=
    mul_le_mul ((Nat.le_ceil B₀).trans (Nat.cast_le.mpr (le_max_left _ _))) (pow_le_pow_right₀ (by linarith [abs_nonneg (Real.log (articleDoublingCutRadius (genusZeroOffsets hb) d))]) (le_max_right _ _))
      (by positivity) (Nat.cast_nonneg _)
  have radii := fun r => (⟨(g2 r).above, (g2 r).le_one, (g2 r).disjoint, fun j => ((g2 r).inv_le j).trans hk⟩ :
    SheetHeightRadii (sheetTau (d := d) (β := b) fun j : Fin 0 => j.elim0) (mixAngle (fun j : Fin 0 => j.elim0) (polygonAngles b d))
      (sheetHole (articleDoublingCutRadius (genusZeroOffsets hb) d) fun j : Fin 0 => j.elim0) (κ r) (k * (1 + |Real.log (articleDoublingCutRadius (genusZeroOffsets hb) d)|) ^ k))
  have small10 : C₂ * (Real.sqrt τ * |Real.log τ|) ≤ C₂ * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hx)) hC₂.le
  have hε : 0 ≤ ε := by positivity
  have el : annulusRadius (realizationCriticalParameter d) (Real.artanh (realizationCriticalParameter d)) = realizationCriticalParameter d :=
    have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd, by linarith⟩)
    annulusRadius_boundary hc.1 hc.2
  have hsm := small3 _ hR (articleDoublingReferenceCutRadius_eq_exp (genusZeroOffsets hb) (genusZeroWaist_pos b d))
  have hadm (r : Bool) : (sheetOperatorData T hR α δ c0 𝔯 h𝔯 r).Admissible C Λ0 (K r) (r1 r) (k * (1 + |Real.log (articleDoublingCutRadius (genusZeroOffsets hb) d)|) ^ k) :=
    ⟨hα, hα1, hδ.le, hδ1.le, hc0, hC, hΛ0, hs.one_le_K r, hs.r1_pos r, hs.r1_le r, hsm, fun j => j.elim0, fun j => j.elim0, radii r, hs.scale r⟩
  refine ⟨?_, ?_, fun r => ⟨_, hadm r⟩, g3.reflections h𝔯 hs (by positivity)⟩
  swap
  · refine SurfaceCharts.exists_remainder _ (by positivity) (by positivity) (fun j => j.elim0) (fun j => ?_) (fun r => ?_)
    · have aw : τ * 1 ≤ τ * (genusZeroNativeData b d).boundaryWeight (residue b j) := le_rfl
      have a0 : 0 < τ * (genusZeroNativeData b d).boundaryWeight (residue b j) := lt_of_lt_of_le (mul_pos ht one_pos) aw
      obtain ⟨rr, kk⟩ := neck_budget (ρ := ρ) (D := D) ht one_pos aw hρH.le hCH (min_le_left _ _) (le_add_of_nonneg_right hB₂)
      have N : PatchwiseQuadratic true flow (articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inr j)) (τ * (genusZeroNativeData b d).boundaryWeight (residue b j)) α ρH CH fun x =>
          0 + halfFrame (realizationCriticalParameter d) ((genusZeroNativeData b d).boundaryAngle (residue b j))
            (doublingHalfNeck h χ.χ ψ (articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inr j)) (residue b j) (B (residue b j)) (v (residue b j)) x) :=
        neckH2 (genusZeroNativeData b d) (-genusZeroGamma b) ⟨rfl, rfl⟩ (residue b j) (B (residue b j)) (v (residue b j)) (hdata _) (h.outerData (residue b j)) _ (neckDN_pos (hH j)) (hcosh j) _
      exact half_neck_remainder_tau (show 0 < α from hα) hα1.le N a0 hρH.le hCH (neckDN_pos (hH j)) rr kk
    · obtain ⟨f, f0, f1, f2⟩ := sheetQ _ _ ⟨rfl, rfl⟩ (sideSheet (endSign r)) (sheetOperatorData T hR α δ c0 𝔯 h𝔯 r) (polygonEquiv b) rfl rfl rfl rfl rfl (hadm r) (hs.r1_inv_le r) (hs.K_le r)
        (genusZero_marks (fun j : Fin 0 => j.elim0) (fun j : Fin 0 => j.elim0) (polygonAngles_coe b d)) (C₂ * (Real.sqrt τ * |Real.log τ|)) (Sum.elim (fun j : Fin 0 => j.elim0) (Z r))
        (by
          rintro (j | j)
          · exact j.elim0
          · change ChartPiece _ _ _ _ _ _ (annulusRadius (realizationCriticalParameter d) (Real.artanh (realizationCriticalParameter d))) _ _ _
            rw [el]
            exact z3 r j)
        (by
          rintro (j | j)
          · exact j.elim0
          · change ChartPieceQuadratic _ _ _ _ _ _ _ (annulusRadius (realizationCriticalParameter d) (Real.artanh (realizationCriticalParameter d))) _ _
            rw [el]
            exact z4 r j)
      have rr : ρ * τ ≤ ρs * τ := mul_le_mul_of_nonneg_right (min_le_right _ _) ht.le
      exact ⟨f, f0, fun W hW => f1 W (hW.trans rr), QuadraticMap.weaken f2 rr (div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) ht.le)⟩
  refine SurfaceCharts.hasGluedOperator hε (by rw [hscale]; positivity) inv (fun e => e.elim0) (fun j => ?_) (fun r => ?_) (fun _ j => j.elim0) (fun r j => ?_)
    ((g3 𝔯 h𝔯 hs (by positivity)).1.elim fun e he => ⟨e, he.1, he.2.2⟩)
  · exact (neck (residue b j) _ _ (hdata _) (h.outerData (residue b j)) _ (neckDN_pos (hH j)) (hcosh j) _).mono n1
  · refine (sheet hR (fun j : Fin 0 => j.elim0) (fun j : Fin 0 => j.elim0) (polygonAngles b d) (polygonAngles_coe b d) κ G radii 𝔯 h𝔯 hs r (sideSheet (endSign r)) (Sum.elim (fun j : Fin 0 => j.elim0) (Z r)) ?_).elim
      fun L hL => ⟨L, hL.1.trans n3, hL.2⟩
    rintro (j | j)
    · exact j.elim0
    · change ChartPiece _ _ _ _ _ _ (annulusRadius (realizationCriticalParameter d) (Real.artanh (realizationCriticalParameter d))) _ _ _
      rw [el]
      exact ⟨(z3 r j).overlap, fun α s z₀ D p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 => ((z3 r j).patches α s z₀ D p1 p2 p3 p4 p5 p6 p7 p8 p9 p10).mono small10⟩
  · refine (cut _ _ _ _ _ (by positivity) hsmall hR4 ((z2 r j).mono (by norm_num) hR.le) (SheetHeightData.mk (T r) _ hR α δ) rfl rfl hα hα1.le _ (fun j => j.elim0) (g2 r) j rfl).elim fun L hL =>
      ⟨L, hL.1, hL.2.trans n2⟩


end Steklov.Realization.Nonlinear
