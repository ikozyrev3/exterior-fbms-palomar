module

public import SteklovLean.Realization.Analytic.GenusZeroGlued
public import SteklovLean.Realization.Analytic.GenusZeroSheetPerturbation
public import SteklovLean.Realization.Assembly.GenusZeroFamily
public import SteklovLean.Realization.Nonlinear.HalfNeckFamilies
public import SteklovLean.Realization.Nonlinear.SheetSurfaceScale

@[expose] public section

/-! The scale of a doubling of genus zero on its sheets: `genusZero_sheet_scale`. -/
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
local instance localInstance_7a3af332_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- **The scale of the surface on the sheets** of a doubling of genus zero is bounded above by the scale of the sheet, and near a centre by the distance to it. -/
theorem genusZero_sheet_scale {b : ℕ} (hb : 1 ≤ b) [NeZero b] (χ : ForceProfileCutoff) {ψ : ℝ → ℝ} {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {P : SteklovLean.Realization.Assembly.GenusZeroParameters} (hP : P.Admissible) {κ : ℝ}
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (CZ : ℝ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ (hd : 0 < d) (hd1 : d ≤ 1 / 2) (X : SteklovLean.Realization.Assembly.GenusZeroData b P.r d), SteklovLean.Realization.Assembly.GenusZeroMember χ.χ α P X →
      ∀ {B : ℝ} {Q : ExteriorAmbient → ℝ}, 0 ≤ B → doublingNormLE (genusZeroNativeData b d) (genusZeroWaist b d) d (X.Q χ.χ α) X.R α κ δ B Q →
      ∀ Z : Bool → Fin b → ℂ → ExteriorAmbient, (∀ r j, IsHalfCollarChart X.a (residue b j) (X.B (residue b j)) (X.v (residue b j)) (endSign r) CZ (Z r j)) →
        (∀ r, CollarPieces (CZ * (Real.sqrt (genusZeroWaist b d) * |Real.log (genusZeroWaist b d)|)) (realizationCriticalParameter d) (5 / 2 * Real.sqrt (genusZeroWaist b d)) (sheetTau (d := d) (β := b) fun j : Fin 0 => j.elim0)
          (mixAngle (fun j : Fin 0 => j.elim0) (polygonAngles b d)) (doublingOuter d (genusZeroWaist b d) (genusZeroNativeData b d) (sideSheet (endSign r))) (Sum.elim (fun j : Fin 0 => j.elim0) (Z r))) → ∀ κ₀ g₀ (r : Bool),
        SheetScaleUpper X.R (20 + 10 / P.δ) (|CZ * (Real.sqrt (genusZeroWaist b d) * |Real.log (genusZeroWaist b d)|)| / (5 / 2 * Real.sqrt (genusZeroWaist b d))) (Real.artanh (realizationCriticalParameter d)) (sheetTau (d := d) (β := b) fun j : Fin 0 => j.elim0) (mixAngle (fun j : Fin 0 => j.elim0) (polygonAngles b d))
          (fun j => annulusRadius (realizationCriticalParameter d) (sheetTau (d := d) (β := b) (fun j : Fin 0 => j.elim0) j)) (fun j => 5 / 2 * Real.sqrt (genusZeroWaist b d) / annulusRadius (realizationCriticalParameter d) (sheetTau (d := d) (β := b) (fun j : Fin 0 => j.elim0) j))
          (annulusRadius (realizationCriticalParameter d)) ((genusZeroCharts hb hd hd1 X.a χ.χ ψ X.B X.v Z κ₀ g₀).X r) := by
  have hm : 0 < forceMass χ.χ := force_mass_pos χ.smooth.continuous χ.nonneg χ.tsupport_subset χ.nonzero
  have gp := genusZeroGamma_pos b
  obtain ⟨_, _, _, _, _, _, err⟩ := doubling_sheetError_scale (genusZero_doublingFamily b) (δ := P.δ) (δ' := δ) (α := α) (κ := κ) (C₀ := P.C₀) hP.2.2.1.1 hP.2.2.1.2 hα hα1.le hδ hδ1
  obtain ⟨_, _, set⟩ := genusZero_sheet_setting b
  filter_upwards [err, set, genusZero_sheet_exterior b, genusZero_half_edgeData b χ.smooth χ.even χ.tsupport_subset χ.nonneg hm hP.1 hP.2.1 hα hα1,
    waist_power gp (show 0 < min (1 / 20) P.δ / (|CZ| + 1) by have := hP.2.2.1.1; positivity) 1 0, waist_power gp (show 0 < min (1 / 40) (1 / (10 * (|CZ| + 1))) by positivity) 0 0,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with d err set ext edge small small' (hd2 : d < 1 / 2) hd hd1 X hX B Q hB norm Z yH pieces κ₀ g₀ r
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
  exact E.2

end Steklov.Realization.Nonlinear
