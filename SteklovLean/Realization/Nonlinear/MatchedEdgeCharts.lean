module

public import SteklovLean.Realization.Analytic.MatchedGlued
public import SteklovLean.Realization.Nonlinear.DoublingSheetCharts
public import SteklovLean.Realization.Nonlinear.FullNeckCharts
public import SteklovLean.Realization.Nonlinear.HalfNeckFamilies

@[expose] public section

/-! **lem:nonlinear, first assertion: all charts of the doubling with `γ, b ≥ 1` are charts with edge of the constructed surface**, uniformly in the force: the full necks, the half necks and the two sheets of `matchedCharts`. -/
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
local instance localInstance_9a460277_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- **The charts of the broken surface are charts with edge of the surface `M`.** The lower bounds of the derivatives are `m` times the conformal factors `a cosh σ` of a neck and `λ(t)` of a sheet. -/
structure _root_.Steklov.Realization.Analytic.SurfaceCharts.AreEdgeCharts {EF EH I : Type} {T : I → ReferenceSheet} (G : SurfaceCharts EF EH I T) (SF : EF → ℝ) (SH : EH → ℝ) (R m : ℝ) (M : Set ExteriorAmbient) : Prop where
  neckF : ∀ e, ∀ x ∈ fullBox (SF e), EdgeChart M (fullBox (SF e)) (0, 1) (m * (G.aF e * Real.cosh x.1)) (fun y => G.pF e + G.qF e (G.YF e y)) x
  neckH : ∀ e, ∀ x ∈ halfBox (SH e), EdgeChart M (halfBox (SH e)) (0, 1) (m * (G.aH e * Real.cosh x.1)) (fun y => G.qH e (G.YH e y)) x
  sheet : ∀ i, ∀ p, filledDoublingA (T i).d ≤ p.1 → (∀ j, sheetHole R (T i).tF j ≤ holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) p) →
    EdgeChart M {q | filledDoublingA (T i).d ≤ q.1} (1, 0) (m * filledDoublingScale (T i).d p.1) (G.X i) p

theorem matched_edgeCharts (γ b : ℕ) [NeZero γ] [NeZero b] (χ : ForceProfileCutoff) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {Kf Kh r₃ CZ : ℝ} (hKf : 0 < Kf) (hKh : 0 < Kh) (hr : 0 < r₃) :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1),
      ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 → ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      let A := referenceData γ b d z
      let τ := referenceWaist γ b d
      let q := normalizedData (branchRadius γ b) hd F τ
      ∀ (_ : ∀ e, neckDNThreshold ≤ q.len (.inl e)) (_ : ∀ e, neckDNThreshold ≤ q.len (.inr e))
        (h : fullGraphs A τ d) (a : collarAtlas A τ d r₃) (B gap : ZMod γ → ℝ × ℝ → ℝ) (P : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ),
      h.ordered → (∀ i, fullMatchedData A τ d α Kf i (B i) (gap i)) → (∀ j, forcedHalfData A τ d α Kh j (P j) (v j)) →
        let G := fun i => h.cylinder hc hc1 i (B i) (gap i) χ.χ
        let D := forcedHalfInputs A τ d α P v χ.χ
        let Q := fun e => range (mixedBridge G (D.patch a) e)
        D.valid a Kh → (∀ i, h.attached hc hc1 i (G i)) → (∀ j, startEdge (D.patch a j) = a.arc 0 j ∧ endEdge (D.patch a j) = a.arc 1 j) → mixedAttachment A τ d G (D.patch a) →
        (∀ X ∈ doublingSurface A τ d Q, 1 ≤ ‖X‖) →
      ∀ (ZF : Bool → Fin γ → ℂ → ExteriorAmbient) (ZH : Bool → Fin b → ℂ → ExteriorAmbient),
        (∀ r j, IsFullCollarChart hc hc1 h (residue γ j) (B (residue γ j)) (gap (residue γ j)) (endSign r) CZ (ZF r j)) →
        (∀ r j, IsHalfCollarChart a (residue b j) (P (residue b j)) (v (residue b j)) (endSign r) CZ (ZH r j)) →
        (∀ r, CollarPieces (CZ * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10)) (realizationCriticalParameter d) (5 / 2 * Real.sqrt τ) (sheetTau (β := b) (matchedHeights A)) (mixAngle (matchedFullAngles A) (matchedHalfAngles A))
          (doublingOuter d τ A (sideSheet (endSign r))) (Sum.elim (ZF r) (ZH r))) →
        ∀ κ g, (matchedCharts hd hd1 hc hc1 F z h a χ.χ ψ B gap P v ZF ZH κ g).AreEdgeCharts (fun e => q.len (.inl e)) (fun e => q.len (.inr e)) q.R m (doublingSurface A τ d Q) := by
  have hm : 0 < forceMass χ.χ := force_mass_pos χ.smooth.continuous χ.nonneg χ.tsupport_subset χ.nonzero
  have gp := half_pos (doublingSourceGamma_pos γ b)
  obtain ⟨m, hm0, sheet⟩ := doubling_sheet_edgeChart (matched_doublingFamily γ b)
  obtain ⟨_, _, set⟩ := matched_sheet_setting γ b
  obtain ⟨_, _, win⟩ := matched_normal_window γ b one_pos one_pos
  obtain ⟨_, _, _, _, _, _, rings⟩ := matched_full_rings γ b χ.smooth χ.even χ.tsupport_subset χ.nonneg hm hKf hα hα1
  refine ⟨min m (1 / 2), lt_min hm0 (by norm_num), ?_⟩
  filter_upwards [sheet, set, win, rings, matched_sheet_exterior γ b, reference_weights γ b, eventually_marks γ b, eventually_matched_centres γ b,
    half_necks_edgeChart_family (matched_doublingFamily γ b) χ.smooth χ.even χ.tsupport_subset χ.nonneg hm hψ h0 h1 hM (K' := Kh) hα hα1,
    matched_half_edgeData γ b χ.smooth χ.even χ.tsupport_subset χ.nonneg hm hr hKh hα hα1,
    matched_full_edgeChart γ b χ.smooth χ.even χ.tsupport_subset χ.nonneg hm hψ h0 h1 hM hKf hα hα1,
    waist_power gp (show 0 < 1 / (20 * (|CZ| + 1)) by positivity) 1 10, waist_power gp (show 0 < min (1 / 40) (1 / (10 * (|CZ| + 1))) by positivity) 0 0]
    with d sheet set win rings ext wts marks cen neckH edge neckF small small' hd hd1 hc hc1 F hF z hz A τ q lF lH h a B gap P v ho dataF dataH G D Q hD hg hq hatt out ZF ZH yF yH pieces κ g
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  obtain ⟨hv, _, _, _, hp, _⟩ := win F hF z hz
  have hcen := cen hd F hF z hz
  have mk := marks hd F hF z hz _ _ _ hcen
  obtain ⟨_, _, near, set⟩ := set F hF z hz
  have set := set h a hc hc1 hg hq hatt
  obtain ⟨z', hz', _, ext⟩ := ext F hF
  have ez : z' = z := Subtype.ext (hz'.trans hz.symm)
  subst ez
  obtain ⟨wF, wH⟩ := wts F hF z' hz
  have fam : matchedFamily γ b d A (doublingVarsigma (input γ b (branchRadius γ b) d 0)) := ⟨⟨F, z', hF, hz, rfl⟩, rfl⟩
  have sm := small' _ hv
  simp only [pow_zero, mul_one] at sm
  change Real.sqrt τ ≤ _ at sm
  have s1 := sm.trans (min_le_left _ _)
  have s2 := sm.trans (min_le_right _ _)
  have C0 : CZ ≤ |CZ| + 1 := by linarith [le_abs_self CZ]
  have Cp : 0 < |CZ| + 1 := by positivity
  have hCτ : CZ * τ ≤ Real.sqrt τ / 10 := by
    rw [le_div_iff₀ (by positivity)] at s2
    have e := Real.mul_self_sqrt ht.le
    calc CZ * τ ≤ (|CZ| + 1) * τ := mul_le_mul_of_nonneg_right C0 ht.le
      _ = Real.sqrt τ * (Real.sqrt τ * (10 * (|CZ| + 1))) / 10 := by linear_combination (-(|CZ| + 1)) * e
      _ ≤ Real.sqrt τ / 10 := by have := mul_le_mul_of_nonneg_left s2 hs.le; linarith
  have hε : CZ * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10) ≤ 1 / 20 := by
    have sm1 := small _ hv
    simp only [pow_one] at sm1
    change Real.sqrt τ * ((d⁻¹ + |Real.log τ|) * d⁻¹ ^ 10) ≤ _ at sm1
    have di : 0 < d⁻¹ := inv_pos.mpr hd
    have x0 : 0 ≤ Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10 := by positivity
    have x1 : Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10 ≤ 1 / (20 * (|CZ| + 1)) := by
      refine le_trans ?_ sm1
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hs.le
    rw [le_div_iff₀ (by positivity)] at x1
    have := mul_le_mul_of_nonneg_right C0 x0
    linarith
  have hcoshF (j : Fin γ) : τ * A.fullWeight (residue γ j) * Real.cosh (q.len (.inl j)) = 5 / 2 * Real.sqrt τ := by
    have e : q.len (.inl j) = _ := normalizedData_len hd F z' hz (.inl j)
    rw [e]
    have w := wF (residue γ j)
    exact cosh_stackingCutLength ht (by linarith [w.1]) (by nlinarith only [w.1, w.2, s1, hs])
  have hcoshH (j : Fin b) : τ * A.boundaryWeight (residue b j) * Real.cosh (q.len (.inr j)) = 5 / 2 * Real.sqrt τ := by
    have e : q.len (.inr j) = _ := normalizedData_len hd F z' hz (.inr j)
    rw [e]
    have w := wH (residue b j)
    exact cosh_stackingCutLength ht (by linarith [w.1]) (by nlinarith only [w.1, w.2, s1, hs])
  have ends (r : Bool) : |endSign r| = 1 := by cases r <;> simp [endSign]
  have inF (i : ZMod γ) : range (G i) ⊆ doublingSurface A τ d Q := fun X hX => .inr (mem_iUnion.mpr ⟨.inl i, hX⟩)
  have inH (j : ZMod b) : range (D.patch a j) ⊆ doublingSurface A τ d Q := fun X hX => .inr (mem_iUnion.mpr ⟨.inr j, hX⟩)
  have edge := edge F hF z' hz a P v dataH hD
  have w16 {w : ℝ} (hw : w ≤ 2) : τ * w * 16 ≤ Real.sqrt τ := by
    have e := Real.mul_self_sqrt ht.le
    nlinarith
  refine ⟨fun e x hx => ?_, fun e x hx => ?_, fun r p hp1 hp2 => ?_⟩
  · refine EdgeChart.weaken (neckF F hF z' hz hc hc1 h ho (residue γ e) _ _ (dataF _) _ (neckDN_pos (lF e)) (hcoshF e) _ (inF _) x hx) ?_
    have : 0 ≤ τ * A.fullWeight (residue γ e) * Real.cosh x.1 := mul_nonneg (mul_nonneg ht.le (by linarith [(wF (residue γ e)).1])) (Real.cosh_pos _).le
    have := mul_le_mul_of_nonneg_right (min_le_right m (1 / 2)) this
    change min m (1 / 2) * (τ * A.fullWeight (residue γ e) * Real.cosh x.1) ≤ _
    linarith
  · refine EdgeChart.weaken (neckH A _ fam (residue b e) _ _ (dataH _) (a.outerData (residue b e)) (edge (residue b e)) _ (neckDN_pos (lH e)) (hcoshH e) (halfFrame _ (A.boundaryAngle (residue b e))) _
      ((D.patch_range a (residue b e)).ge.trans (inH _)) x hx) ?_
    have : 0 ≤ τ * A.boundaryWeight (residue b e) * Real.cosh x.1 := mul_nonneg (mul_nonneg ht.le (by linarith [(wH (residue b e)).1])) (Real.cosh_pos _).le
    have := mul_le_mul_of_nonneg_right (min_le_right m (1 / 2)) this
    change min m (1 / 2) * (τ * A.boundaryWeight (residue b e) * Real.cosh x.1) ≤ τ * A.boundaryWeight (residue b e) * Real.cosh x.1 / 2
    linarith
  · have lp (j) : 0 < annulusRadius (realizationCriticalParameter d) (sheetTau (β := b) (matchedHeights A) j) := annulusRadius_pos hc hc1 _
    refine EdgeChart.weaken (sheet A _ fam Q set near ext out (sideSheet (endSign r)) (centreEquiv γ b) _ _ mk _ _ hε (pieces r) (fun ret pos apart => ?_) p hp1 fun j => ?_)
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (annulusRadius_pos hc hc1 p.1).le)
    · rintro (j | j) y ys y1 y2
      · obtain ⟨⟨V, _⟩, eP⟩ := rings F hF z' hz hc hc1 h ho (residue γ j) _ _ (dataF _)
        have hh : Real.artanh (realizationCriticalParameter d) + 1 ≤ (sheetTau (β := b) (matchedHeights A) (.inl j) : ℝ) := hp (residue γ j)
        have l1 : 5 * Real.sqrt τ ≤ annulusRadius (realizationCriticalParameter d) (sheetTau (β := b) (matchedHeights A) (.inl j)) := by
          have c2 : 1 / 2 ≤ realizationCriticalParameter d := realizationCriticalParameter_ge_half hd1
          have a0 : 0 ≤ Real.artanh (realizationCriticalParameter d) := Real.artanh_nonneg hc.le
          have b0 := annulusRadius_boundary hc hc1
          have : annulusRadius (realizationCriticalParameter d) (Real.artanh (realizationCriticalParameter d)) ≤ annulusRadius (realizationCriticalParameter d) (sheetTau (β := b) (matchedHeights A) (.inl j)) :=
            mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg a0, abs_of_nonneg (by linarith)]; linarith)) (neckScale_pos hc hc1).le
          linarith
        exact full_collar_mem (j := .inl j) hc hc1 (yF r j) (ends r) ht hCτ V (w16 (wF (residue γ j)).2) (eP.ge.trans (inF _)) mk ret pos apart rfl l1 hh y1 y2
      · exact half_collar_mem (j := .inr j) (yH r j) (ends r) ht (by linarith) hCτ (realizationCriticalParameter_ge_half hd1) hc1 (edge (residue b j)).valid (w16 (wH (residue b j)).2) ((D.patch_range a (residue b j)).ge.trans (inH _)) mk ret pos apart rfl
          (ys rfl) y1 y2
    · have k := hp2 j
      rw [norm_centreCoord (lp j)]
      exact (div_le_iff₀' (lp j)).mp k


end Steklov.Realization.Nonlinear
