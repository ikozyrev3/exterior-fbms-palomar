module

public import SteklovLean.Realization.Analytic.GenusZeroSheetPerturbation
public import SteklovLean.Realization.Nonlinear.MatchedEdgeCharts

@[expose] public section

/-! **lem:nonlinear, first assertion: all charts of the doubling of genus zero are charts with edge of the constructed surface**: the half necks and the two sheets of `genusZeroCharts`. -/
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
local instance localInstance_a391f4da_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem genusZero_edgeCharts {b : ℕ} (hb : 1 ≤ b) [NeZero b] (χ : ForceProfileCutoff) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {K r₃ CZ : ℝ} (hK : 0 < K) (hr : 0 < r₃) :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ (hd : 0 < d) (hd1 : d ≤ 1 / 2),
      let A := genusZeroNativeData b d
      let τ := genusZeroWaist b d
      ∀ (_ : ∀ e, neckDNThreshold ≤ articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inr e))
        (a : collarAtlas A τ d r₃) (B : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ), polygonFields d B v → polygonMarks d B →
        let D : HalfInputs (ZMod b) := ⟨χ.χ, fun _ => τ, fun _ => 0, α, B, v⟩
        let F := D.patch a
        let Q : Fin 0 ⊕ ZMod b → Set ExteriorAmbient := Sum.elim (fun k => Fin.elim0 k) fun j => range (F j)
        D.valid a K → Topology.IsClosedEmbedding (bridgeFamilyMap (A := fun _ : ZMod b => ↥coreAngles) F) →
        (∀ j, startEdge (F j) = a.arc 0 j ∧ endEdge (F j) = a.arc 1 j) →
        realizesAttachment (retainedSheets A τ d) (⋃ j, range (F j))
          (fun p : Σ _ : ZMod b, ↥coreAngles => startEdge (F p.1) p.2)
          (fun p : Σ _ : ZMod b, ↥coreAngles => endEdge (F p.1) p.2)
          (bridgeFamilyMap (A := fun _ : ZMod b => ↥coreAngles) F) →
        (∀ X ∈ doublingSurface A τ d Q, 1 ≤ ‖X‖) →
      ∀ Z : Bool → Fin b → ℂ → ExteriorAmbient,
        (∀ r j, IsHalfCollarChart a (residue b j) (B (residue b j)) (v (residue b j)) (endSign r) CZ (Z r j)) →
        (∀ r, CollarPieces (CZ * (Real.sqrt τ * |Real.log τ|)) (realizationCriticalParameter d) (5 / 2 * Real.sqrt τ) (sheetTau (d := d) (β := b) fun j : Fin 0 => j.elim0) (mixAngle (fun j : Fin 0 => j.elim0) (polygonAngles b d))
          (doublingOuter d τ A (sideSheet (endSign r))) (Sum.elim (fun j : Fin 0 => j.elim0) (Z r))) →
        ∀ κ g, (genusZeroCharts hb hd hd1 a χ.χ ψ B v Z κ g).AreEdgeCharts (fun e => articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inl e))
          (fun e => articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inr e)) (articleDoublingCutRadius (genusZeroOffsets hb) d) m (doublingSurface A τ d Q) := by
  have hm : 0 < forceMass χ.χ := force_mass_pos χ.smooth.continuous χ.nonneg χ.tsupport_subset χ.nonzero
  have gp := genusZeroGamma_pos b
  obtain ⟨m, hm0, sheet⟩ := doubling_sheet_edgeChart (genusZero_doublingFamily b)
  obtain ⟨_, _, set⟩ := genusZero_sheet_setting b
  refine ⟨min m (1 / 2), lt_min hm0 (by norm_num), ?_⟩
  filter_upwards [sheet, set, genusZero_sheet_exterior b,
    half_necks_edgeChart_family (genusZero_doublingFamily b) χ.smooth χ.even χ.tsupport_subset χ.nonneg hm hψ h0 h1 hM (K' := K) hα hα1,
    genusZero_half_edgeData b χ.smooth χ.even χ.tsupport_subset χ.nonneg hm hr hK hα hα1,
    waist_power gp (show 0 < 1 / (20 * (|CZ| + 1)) by positivity) 1 0, waist_power gp (show 0 < min (1 / 40) (1 / (10 * (|CZ| + 1))) by positivity) 0 0,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with d sheet set ext neckH edge small small' (hd2 : d < 1 / 2) hd hd1 A τ lH a B v hf hk D F Q hD emb hq hatt out Z yH pieces κ g
  have hcc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd, by linarith⟩)
  have ht : 0 < τ := genusZeroWaist_pos b d
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have mk := genusZero_marks (d := d) (fun j : Fin 0 => j.elim0) (fun j : Fin 0 => j.elim0) (polygonAngles_coe b d)
  obtain ⟨_, near, set⟩ := set
  have set := set a emb hq hatt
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
      _ ≤ Real.sqrt τ / 10 := by have := mul_le_mul_of_nonneg_left s2 hs.le; linarith
  have hε : CZ * (Real.sqrt τ * |Real.log τ|) ≤ 1 / 20 := by
    have sm1 := small _ le_rfl
    simp only [pow_one, pow_zero, mul_one] at sm1
    change Real.sqrt τ * (d⁻¹ + |Real.log τ|) ≤ _ at sm1
    have di : 0 < d⁻¹ := inv_pos.mpr hd
    have x0 : 0 ≤ Real.sqrt τ * |Real.log τ| := by positivity
    have x1 : Real.sqrt τ * |Real.log τ| ≤ 1 / (20 * (|CZ| + 1)) := (mul_le_mul_of_nonneg_left (by linarith) hs.le).trans sm1
    rw [le_div_iff₀ (by positivity)] at x1
    have := mul_le_mul_of_nonneg_right C0 x0
    linarith
  have hcosh (j : Fin b) : τ * A.boundaryWeight (residue b j) * Real.cosh (articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inr j)) = 5 / 2 * Real.sqrt τ := by
    rw [articleDoublingReferenceNeckLength_eq_source (genusZeroOffsets hb) (genusZeroWaists b) (.inr j) ht]
    change τ * 1 * Real.cosh (Real.arcosh (5 / 2 * Real.sqrt τ / (τ * 1))) = _
    rw [mul_one, Real.cosh_arcosh, mul_div_cancel₀ _ ht.ne']
    rw [le_div_iff₀ ht]
    nlinarith only [sq, s1, hs]
  have ends (r : Bool) : |endSign r| = 1 := by cases r <;> simp [endSign]
  have inH (j : ZMod b) : range (D.patch a j) ⊆ doublingSurface A τ d Q := fun X hX => .inr (mem_iUnion.mpr ⟨.inr j, hX⟩)
  have edge := edge a B v hf hk hD
  have dataH := genusZero_forcedHalfData ⟨hd, hd2⟩ hf hk a hD
  have eD := genusZero_forcedInputs b ⟨hd, hd2⟩ α B v χ.χ
  have eD' (j : ZMod b) : D.chartBridge a j = (forcedHalfInputs A τ d α B v χ.χ).chartBridge a j := by rw [eD]
  have w16 : τ * 16 ≤ Real.sqrt τ := by nlinarith
  refine ⟨fun e => e.elim0, fun e x hx => ?_, fun r p hp1 hp2 => ?_⟩
  · refine EdgeChart.weaken (neckH A _ ⟨rfl, rfl⟩ (residue b e) _ _ (dataH _) (a.outerData (residue b e)) (by have := edge (residue b e); rw [eD'] at this; exact this) _ (neckDN_pos (lH e)) (hcosh e)
      (halfFrame _ (A.boundaryAngle (residue b e))) _ (by
        have k := (D.patch_range a (residue b e)).ge.trans (inH _)
        rw [eD'] at k
        exact k) x hx) ?_
    have : 0 ≤ τ * A.boundaryWeight (residue b e) * Real.cosh x.1 := mul_nonneg (mul_nonneg ht.le (zero_le_one (α := ℝ))) (Real.cosh_pos _).le
    have := mul_le_mul_of_nonneg_right (min_le_right m (1 / 2)) this
    change min m (1 / 2) * (τ * A.boundaryWeight (residue b e) * Real.cosh x.1) ≤ τ * A.boundaryWeight (residue b e) * Real.cosh x.1 / 2
    linarith
  · have lp (j) : 0 < annulusRadius (realizationCriticalParameter d) (sheetTau (d := d) (β := b) (fun j : Fin 0 => j.elim0) j) := annulusRadius_pos hcc.1 hcc.2 _
    refine EdgeChart.weaken (sheet A _ ⟨rfl, rfl⟩ Q set near ext out (sideSheet (endSign r)) (polygonEquiv b) _ _ mk _ _ hε (pieces r) (fun ret pos apart => ?_) p hp1 fun j => ?_)
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (annulusRadius_pos hcc.1 hcc.2 p.1).le)
    · rintro (j | j) y ys y1 y2
      · exact j.elim0
      · exact half_collar_mem (j := .inr j) (yH r j) (ends r) ht (by linarith) hCτ (realizationCriticalParameter_ge_half hd1) hcc.2 (edge (residue b j)).valid w16 ((D.patch_range a (residue b j)).ge.trans (inH _)) mk ret pos apart rfl
          (ys rfl) y1 y2
    · have k := hp2 j
      rw [norm_centreCoord (lp j)]
      exact (div_le_iff₀' (lp j)).mp k


end Steklov.Realization.Nonlinear
