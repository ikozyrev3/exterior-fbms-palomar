module

public import SteklovLean.Realization.Assembly.DoublingSheetSources
public import SteklovLean.Realization.Assembly.ScaleNearCentre

@[expose] public section

/-! **The scale on the sheets of a doubling**: the Lipschitz bound along the chart of the sheet, and the bound by the conformal factor away from the collars. -/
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
local instance localInstance_6f9f3000_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩


theorem doublingNormLE_zero {U V : Type} [Fintype U] [Fintype V] {c : ℝ} (A : FiniteDoublingData c U V) (τ d : ℝ) (P : U ⊕ V → Set ExteriorAmbient) (R : ExteriorAmbient → ℝ) (α κ δ : ℝ) : doublingNormLE A τ d P R α κ δ 0 (fun _ => 0) := by
  refine ⟨fun e X _ => ⟨by simp, fun Y _ => by simp⟩, fun i x _ _ => ⟨by simp, fun Y _ => by simp⟩, fun i => ?_⟩
  simp [endNormFrom]

/-- The scale at a point of the sheet is at most three times the conformal factor. -/
theorem doublingScale_sheet_le {U V : Type} [Fintype U] [Fintype V] {c τ d δ : ℝ} {A : FiniteDoublingData c U V} {P : U ⊕ V → Set ExteriorAmbient} {s : U ⊕ V → ExteriorAmbient → ℝ} {R : ExteriorAmbient → ℝ} (hn : 1 / 4 ≤ neckScale c) (hδ : 0 < δ) (hδ1 : 2 * δ ≤ 1 / 8192)
    (h : doublingScale A τ d δ P s R) {i : Fin 2} {q : Ici (Real.artanh c) × AddCircle (2 * Real.pi)} (hq : q ∈ verticalSheets A τ d i) : R (outerSheet c (doublingSheets τ d A i) q) ≤ 3 * annulusRadius c q.1 := by
  have low : 1 / 4 ≤ annulusRadius c q.1 := hn.trans (le_mul_of_one_le_right (by linarith) (Real.one_le_cosh _))
  obtain ⟨h1, -, h3, -⟩ := h.2.2 i q hq
  by_cases near : ∃ e, ‖outerSheet c (doublingSheets τ d A i) q - centrePoint A e‖ ≤ δ
  · obtain ⟨e, he⟩ := near
    have := (h1 e he).2.2
    linarith
  · push Not at near
    have := (h3 fun e => (near e).le).2
    linarith

/-- **The sheets of a doubling.** -/
theorem doubling_sheet_upper (γ b : ℕ) [NeZero γ] [NeZero b] (χ : ForceProfileCutoff) {ψ : ℝ → ℝ} {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {P : DoublingParameters} (hP : P.Admissible) (CZ : ℝ) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ (hd : 0 < d) (hd1 : d ≤ 1 / 2) (F : IndependentDoublingForces γ b), ‖F‖ ≤ d ^ 2 → ∀ X : DoublingData γ b P.r d, DoublingMember χ.χ α P F X →
      ∀ (ZF : Bool → Fin γ → ℂ → ExteriorAmbient) (ZH : Bool → Fin b → ℂ → ExteriorAmbient),
        (∀ r j, IsFullCollarChart X.hu X.hu1 X.h (residue γ j) (X.B (residue γ j)) (X.gap (residue γ j)) (endSign r) CZ (ZF r j)) →
        (∀ r j, IsHalfCollarChart X.a (residue b j) (X.V (residue b j)) (X.v (residue b j)) (endSign r) CZ (ZH r j)) →
        (∀ r, CollarPieces (CZ * (Real.sqrt (referenceWaist γ b d) * |Real.log (referenceWaist γ b d)| * d⁻¹ ^ 10)) (realizationCriticalParameter d) (5 / 2 * Real.sqrt (referenceWaist γ b d)) (sheetTau (β := b) (matchedHeights X.A))
          (mixAngle (matchedFullAngles X.A) (matchedHalfAngles X.A)) (doublingOuter d (referenceWaist γ b d) X.A (sideSheet (endSign r))) (Sum.elim (ZF r) (ZH r))) → ∀ κ₀ g₀,
        let q := normalizedData (branchRadius γ b) hd F (referenceWaist γ b d)
        let G := matchedCharts hd hd1 X.hu X.hu1 F X.z X.h X.a χ.χ ψ X.B X.gap X.V X.v ZF ZH κ₀ g₀
        let T : Bool → ReferenceSheet := fun r => (matchedSheets hd hd1 F X.z r).toSheet (κ₀ r) (g₀ r)
        ∀ r : Bool, SheetLipschitz (T r) q.R Λ (fun p => X.R (G.X r p)) ∧ ∀ p ∈ closedOutside (T r) q.R, (∀ j, 7 / 4 * sheetHole q.R (T r).tF j ≤ holeDist (sheetTau (T r).tF j) (mixAngle (T r).θF (T r).θH j) p) → X.R (G.X r p) ≤ 3 * filledDoublingScale (T r).d p.1 := by
  have hm : 0 < forceMass χ.χ := force_mass_pos χ.smooth.continuous χ.nonneg χ.tsupport_subset χ.nonzero
  have gp := half_pos (doublingSourceGamma_pos γ b)
  obtain ⟨hr0, hK0, hL0, ⟨hδs, hδs1⟩, -⟩ := hP
  obtain ⟨L, Λ, C₁, hL, hΛ, hC₁, err⟩ := doubling_sheetError (matched_doublingFamily γ b) (δ := P.δ) (δ' := 0) (α := α) (κ := 1) (C₀ := P.C₀) hδs hδs1 hα hα1.le le_rfl zero_le_one
  obtain ⟨_, _, -, -, away⟩ := doubling_sheets_away_bounds (matched_doublingFamily γ b)
  obtain ⟨_, _, set⟩ := matched_sheet_setting γ b
  obtain ⟨_, _, win⟩ := matched_normal_window γ b one_pos one_pos
  obtain ⟨_, _, _, _, _, _, rings⟩ := matched_full_rings γ b χ.smooth χ.even χ.tsupport_subset χ.nonneg hm hK0 hα hα1
  refine ⟨Λ, hΛ, ?_⟩
  filter_upwards [err, away, set, win, rings, matched_sheet_exterior γ b, reference_weights γ b, eventually_marks γ b, eventually_matched_centres γ b,
    matched_half_edgeData γ b χ.smooth χ.even χ.tsupport_subset χ.nonneg hm hr0 hL0 hα hα1,
    waist_power gp (show 0 < min (1 / 20) (P.δ / Real.exp 5) / (|CZ| + 1) by positivity) 1 20, waist_power gp (show 0 < min (1 / 40) (1 / (10 * (|CZ| + 1))) by positivity) 0 0,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with d err away set win rings ext wts marks cen edge small small' (hd2 : d < 1 / 2) hd hd1 F hF X hX ZF ZH yF yH pieces κ₀ g₀ q G T r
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
          ((X.D χ.χ α).patch_range X.a (residue b j)).ge mk ret pos apart5 rfl (ys rfl) y1 y2) (fun _ => 0) 0 le_rfl (doublingNormLE_zero _ _ _ _ _ _ _ _)
  refine ⟨E.lip, fun p hp far => ?_⟩
  obtain ⟨ret, -, -⟩ := away X.A _ ⟨⟨F, X.z, hF, hz, rfl⟩, rfl⟩ (X.Q χ.χ α) set near ext (sideSheet (endSign r)) (centreEquiv γ b) _ _ mk
  have qR : q.R = 5 / 2 * Real.sqrt τ := rfl
  have far' (j) : 7 / 4 * (5 / 2 * Real.sqrt τ) ≤ annulusRadius (realizationCriticalParameter d) (sheetTau (β := b) (matchedHeights X.A) j) * holeDist (sheetTau (β := b) (matchedHeights X.A) j) (mixAngle (matchedFullAngles X.A) (matchedHalfAngles X.A) j) p := by
    have k : 7 / 4 * (5 / 2 * Real.sqrt τ / annulusRadius (realizationCriticalParameter d) (sheetTau (β := b) (matchedHeights X.A) j)) ≤ _ := far j
    have m := mul_le_mul_of_nonneg_left k (hl j).le
    refine le_trans (le_of_eq ?_) m
    have gen (x l : ℝ) (h : l ≠ 0) : 7 / 4 * x = l * (7 / 4 * (x / l)) := by field_simp
    exact gen _ _ (hl j).ne'
  have mem : StackOuter.cylinderPoint (Real.artanh (realizationCriticalParameter d)) p ∈ verticalSheets X.A τ d (sideSheet (endSign r)) :=
    ret p hp.1 (fun j => lt_of_lt_of_le (by change 37 / 10 * Real.sqrt τ < _; linarith) (far' j)) fun j => .inl (lt_of_lt_of_le (by change 43 / 10 * Real.sqrt τ < _; linarith) (far' j))
  have eX : G.X r p = outerSheet (realizationCriticalParameter d) (doublingSheets τ d X.A (sideSheet (endSign r))) (StackOuter.cylinderPoint (Real.artanh (realizationCriticalParameter d)) p) := by
    refine gluedChart_away hl (doublingOuter_periodic X.A _) (fun j => (pieces r j).1) hp.1 fun j => ?_
    rw [norm_centreCoord (hl j)]
    exact le_trans (by change _ ≤ 7 / 4 * (5 / 2 * Real.sqrt τ); change 33 / 20 * (5 / 2 * Real.sqrt τ) ≤ _; linarith) (far' j)
  have e1 : ((StackOuter.cylinderPoint (Real.artanh (realizationCriticalParameter d)) p).1 : ℝ) = p.1 := max_eq_right hp.1
  have k := doublingScale_sheet_le (critical_neck_lower hd hd2) hδs hδs1 hRs mem
  rw [e1, ← eX] at k
  exact k


end SteklovLean.Realization.Assembly
