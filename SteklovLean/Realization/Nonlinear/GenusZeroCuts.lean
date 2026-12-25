module

public import SteklovLean.Realization.Analytic.GenusZeroSheetPerturbation
public import SteklovLean.Realization.Nonlinear.CollarPieces
public import SteklovLean.Realization.Nonlinear.HalfCuts

@[expose] public section

/-! **The half cuts of the constructed doublings of genus zero** satisfy `IsHalfCut`, for all small `d`. -/
noncomputable section
open scoped NNReal Topology ContDiff
open Set Metric Filter Function
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Collar Jets Interface
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.StackOuter hiding planeC
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option autoImplicit false
local instance localInstance_c7cc9c92_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- **The half cuts of the doublings of genus zero.** The index of the end of the half neck `j` on the sheet `r` is `(j, r)`. -/
theorem genusZero_isHalfCut {b : ℕ} (hb : 1 ≤ b) [NeZero b] (χ : ForceProfileCutoff) {ψ : ℝ → ℝ} (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {r₃ CZ e₀ R₀ : ℝ} (he₀ : 0 < e₀) (hR₀ : 0 < R₀) (hCZ : 0 ≤ CZ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ (hd : 0 < d) (hd1 : d ≤ 1 / 2) (_ : 0 < articleDoublingCutRadius (genusZeroOffsets hb) d)
      (_ : ∀ e, neckDNThreshold ≤ articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inr e)),
      let A := genusZeroNativeData b d
      let τ := genusZeroWaist b d
      ∀ (a : collarAtlas A τ d r₃) (B : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ) (Z : Bool → Fin b → ℂ → ExteriorAmbient),
        (∀ r j, IsHalfCollarChart a (residue b j) (B (residue b j)) (v (residue b j)) (endSign r) CZ (Z r j)) →
        (∀ r, CollarPieces (CZ * (Real.sqrt τ * |Real.log τ|)) (realizationCriticalParameter d) (5 / 2 * Real.sqrt τ) (sheetTau (d := d) (β := b) fun j : Fin 0 => j.elim0) (mixAngle (fun j : Fin 0 => j.elim0) (polygonAngles b d))
          (doublingOuter d τ A (sideSheet (endSign r))) (Sum.elim (fun j : Fin 0 => j.elim0) (Z r))) →
        ∀ κ g, (∀ r j, sheetHole (articleDoublingCutRadius (genusZeroOffsets hb) d) ((genusZeroSheets hb hd hd1 r).toSheet (κ r) (g r)).tF j < κ r j) → ∀ (j : Fin b) (r : Bool),
        let G := genusZeroCharts hb hd hd1 a χ.χ ψ B v Z κ g
        IsHalfCut ((genusZeroSheets hb hd hd1 r).toSheet (κ r) (g r)) (fun q => 0 + G.qH j (G.YH j q)) (G.X r) (Z r j) j (A.boundaryAngle (residue b j)) (G.aH j)
          (articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inr j)) (endSign r) (articleDoublingCutRadius (genusZeroOffsets hb) d) e₀ R₀ := by
  have gp := genusZeroGamma_pos b
  obtain ⟨ε₁, hε₁, seam⟩ := (genusZero_doublingFamily b).seam
  filter_upwards [seam, waist_power gp (show 0 < min (min (ε₁ / 15) (1 / 10)) (min (R₀ * (2 / 5)) (1 / (4 * (CZ + 1)))) by positivity) 0 0, waist_power gp (show 0 < e₀ / (CZ + 1) by positivity) 1 0]
    with d seam small small' hd hd1 hR hH A τ a B v Z yH pieces κ g hκ j r G
  have hcc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd, by linarith⟩)
  have c2 : 1 / 2 ≤ realizationCriticalParameter d := realizationCriticalParameter_ge_half hd1
  have c3 : realizationCriticalParameter d ≤ 3 / 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have ht : 0 < τ := genusZeroWaist_pos b d
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have sq := Real.mul_self_sqrt ht.le
  have sm := small _ le_rfl
  simp only [pow_zero, mul_one] at sm
  change Real.sqrt τ ≤ _ at sm
  have s1 := (sm.trans (min_le_left _ _)).trans (min_le_left _ _)
  have s2 := (sm.trans (min_le_left _ _)).trans (min_le_right _ _)
  have s3 := (sm.trans (min_le_right _ _)).trans (min_le_left _ _)
  have s4 := (sm.trans (min_le_right _ _)).trans (min_le_right _ _)
  have eR : articleDoublingCutRadius (genusZeroOffsets hb) d = 5 / 2 * Real.sqrt τ := rfl
  have hCτ : CZ * τ ≤ 1 / 4 := by
    rw [le_div_iff₀ (by positivity)] at s4
    have h1 : τ ≤ Real.sqrt τ := by nlinarith
    calc CZ * τ ≤ (CZ + 1) * Real.sqrt τ := mul_le_mul (by linarith) h1 ht.le (by positivity)
      _ ≤ 1 / 4 := by linarith
  have hε : CZ * (Real.sqrt τ * |Real.log τ|) ≤ e₀ := by
    have sm1 := small' _ le_rfl
    simp only [pow_one, pow_zero, mul_one] at sm1
    change Real.sqrt τ * (d⁻¹ + |Real.log τ|) ≤ _ at sm1
    have di : 0 < d⁻¹ := inv_pos.mpr hd
    have x0 : 0 ≤ Real.sqrt τ * |Real.log τ| := by positivity
    have x1 : Real.sqrt τ * |Real.log τ| ≤ e₀ / (CZ + 1) := (mul_le_mul_of_nonneg_left (by linarith) hs.le).trans sm1
    rw [le_div_iff₀ (by positivity)] at x1
    linarith
  have hcosh : τ * A.boundaryWeight (residue b j) * Real.cosh (articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inr j)) = 5 / 2 * Real.sqrt τ := by
    rw [articleDoublingReferenceNeckLength_eq_source (genusZeroOffsets hb) (genusZeroWaists b) (.inr j) ht]
    change τ * 1 * Real.cosh (Real.arcosh (5 / 2 * Real.sqrt τ / (τ * 1))) = _
    rw [mul_one, Real.cosh_arcosh, mul_div_cancel₀ _ ht.ne']
    rw [le_div_iff₀ ht]
    nlinarith only [sq, s2, hs]
  have mk := genusZero_marks (d := d) (fun j : Fin 0 => j.elim0) (fun j : Fin 0 => j.elim0) (polygonAngles_coe b d)
  have ab := annulusRadius_boundary hcc.1 hcc.2
  have low (k : Fin 0 ⊕ Fin b) : 1 / 2 ≤ annulusRadius (realizationCriticalParameter d) (sheetTau (d := d) (β := b) (fun j : Fin 0 => j.elim0) k) := by
    rcases k with k | k
    · exact k.elim0
    · exact c2.trans_eq ab.symm
  have ha : 0 < τ * A.boundaryWeight (residue b j) := mul_pos ht (one_pos (α := ℝ))
  have piece := (pieces r (.inr j))
  have orth : EdgeOrthogonal (5 / 2 * Real.sqrt τ) (Z r j) ∧ EdgeSmooth (5 / 2 * Real.sqrt τ) (Z r j) := by
    rcases piece.2 with h | h
    · exact h.2
    · change Real.artanh (realizationCriticalParameter d) + 1 ≤ Real.artanh (realizationCriticalParameter d) at h
      linarith
  obtain ⟨f, Ψ, gr⟩ := doublingHalfNeck_graph a (χ := χ.χ) h1 (S := articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inr j)) (residue b j) (B (residue b j)) (v (residue b j)) ha r (yH r j)
  exact
    { angle := rfl
      lower := c2
      upper := c3
      sheet := ⟨_, _, rfl, rfl⟩
      graph := ⟨CZ * τ, f, Ψ, by positivity, hCτ, by
        have e1 : (2 / 5 * articleDoublingCutRadius (genusZeroOffsets hb) d) = Real.sqrt τ := by rw [eR]; ring
        have e2 : (fun q => 0 + G.qH j (G.YH j q)) = fun q => G.qH j (G.YH j q) := funext fun q => zero_add _
        rw [e1, e2]
        exact gr⟩
      waist := ha
      length := neckDN_pos (hH j)
      sign := by cases r <;> simp [endSign]
      radius := hR
      cut := hcosh
      small := by rw [eR]; linarith
      collar := by
        refine ⟨CZ * (Real.sqrt τ * |Real.log τ|), by positivity, hε, orth.1, ?_⟩
        have k := piece.1.patches
        change ∀ (α s : ℝ) (z₀ : ℂ) (D : Set (ℝ × ℝ)), _ at k
        intro α s z₀ D p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
        have el : annulusRadius (realizationCriticalParameter d) (sheetTau (d := d) (β := b) (fun j : Fin 0 => j.elim0) (.inr j)) = realizationCriticalParameter d := ab
        rw [el] at k
        exact k α s z₀ D p1 p2 p3 p4 (le_add_of_nonneg_right (div_nonneg p5 hcc.1.le)) p6 p7 p8 (fun v hv => lt_add_of_pos_right _ (div_pos (p9 v hv) hcc.1)) p10
      edge := orth.2
      apart := mk.apart (seam A _ ⟨rfl, rfl⟩) low (by positivity) (by linarith)
      collarSize := hκ r (.inr j) }


end Steklov.Realization.Nonlinear
