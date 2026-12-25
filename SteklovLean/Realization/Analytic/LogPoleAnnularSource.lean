module

public import SteklovLean.Realization.Analytic.SheetHeightNorm

@[expose] public section

/-! For lem:sheet: the correction in the monopole of a half centre has a source `O(1/r²)` with all annular Hölder bounds. Hence
its height norm on the sheet with all holes is at most a power of `1 + |log R|`. -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_1018ff33_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The size of the residual of the logarithmic seed as a hole source. -/
def logPoleSourceSize {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) : ℝ := 1 + 32 * Real.exp 8 * logPoleFullFlatResidualBudget hα1

theorem logPoleSourceSize_pos {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) : 0 < logPoleSourceSize hα1 := by
  unfold logPoleSourceSize; positivity [logPoleFullFlatResidualBudget_nonneg hα1]

theorem logPoleCompactMetricResidual_isAnnularHoleSource {d R : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (t : Ici (filledDoublingA d)) (θ0 : ℝ) (ht : t.val = filledDoublingA d) (hR : 0 < R) (hR1 : R ≤ 1) :
    IsAnnularHoleSource (filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val, θ0)) R (logPoleSourceSize hα1)
      (logPoleCompactMetricResidual hd0 hd hα1 t hR hR1) := by
  have hE := logPoleFullFlatResidualBudget_nonneg hα1
  have hk := filledDoublingScale_pos hd0 hd t.property
  have hre {z : ℂ} (hz : z ∈ filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val, θ0)) : 0 ≤ z.re := by
    rw [mem_filledDoublingComplexEndDomain_iff hk] at hz
    change _ * (filledDoublingA d - t.val) ≤ _ at hz
    rwa [ht, sub_self, mul_zero] at hz
  have hzero (z : ℂ) (hz : 2 ≤ ‖z‖) : values (logPoleCompactMetricResidual hd0 hd hα1 t hR hR1).val z = 0 :=
    logPoleContinuedMetricResidualSource_zero_outer hd0 hd hα1 t hR hR1 z hz
  have hN : 0 ≤ 32 * Real.exp 8 * logPoleFullFlatResidualBudget hα1 := by positivity
  have hle : 32 * Real.exp 8 * logPoleFullFlatResidualBudget hα1 ≤ logPoleSourceSize hα1 := by unfold logPoleSourceSize; linarith
  have hC := (logPoleSourceSize_pos hα1).le
  refine ⟨⟨fun z _ hz => ?_, ?_, fun z _ hz => hzero z hz⟩, fun s => ?_, hzero⟩
  · rcases le_or_gt 2 ‖z‖ with h | h
    · rw [hzero z h, abs_zero]
      positivity
    · have hz0 : 0 < ‖z‖ := hR.trans_le hz
      refine (abs_logPoleContinuedMetricResidualSource_le_envelope hd0 hd hα1 t hR hR1 z).trans ?_
      rw [max_eq_right hz, div_le_div_iff₀ hz0 (by positivity)]
      have h1 : 2 * Real.exp 8 * logPoleFullFlatResidualBudget hα1 * ‖z‖ ≤ logPoleSourceSize hα1 := by
        have h2 : 0 ≤ Real.exp 8 * logPoleFullFlatResidualBudget hα1 := by positivity
        nlinarith
      calc _ = 2 * Real.exp 8 * logPoleFullFlatResidualBudget hα1 * ‖z‖ * ‖z‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 hz0.le
  · refine (scaledNorm_logPoleContinuedMetricResidualSource_le hd0 hd hα1 t hR hR1).trans ?_
    have h1 : R ^ 2 ≤ R := pow_le_of_le_one hR.le hR1 two_ne_zero
    exact div_le_div₀ hC hle (by positivity) h1
  · obtain ⟨s, hs⟩ := s
    have hs0 : 0 < s := hR.trans_le hs.1
    have e : sourceRestriction {z : ℂ | z ∈ filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val, θ0) ∧
        s ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * s} (logPoleCompactMetricResidual hd0 hd hα1 t hR hR1).val =
        sourceRestriction {z : ℂ | z ∈ filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val, θ0) ∧
        s ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * s} (logPoleContinuedMetricResidualSource hd0 hd hα1 t hs0 hs.2) := by
      refine source_ext fun z => ?_
      exact logPoleContinuedMetricResidualSource_change_radius hd0 hd hα1 t hR hR1 hs0 hs.2 (hre z.property.1)
        (hs.1.trans z.property.2.1) z.property.2.1
    change sourceScaledHolderNorm s (s ^ 2 • sourceRestriction _ (logPoleCompactMetricResidual hd0 hd hα1 t hR hR1).val) ≤ _
    rw [e]
    have h1 := (scaledNorm_sourceRestriction_le hs0.le {z : ℂ | z ∈ filledDoublingComplexEndDomain d
      (filledDoublingScale d t.val) (t.val, θ0) ∧ s ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * s} _).trans
      (scaledNorm_logPoleContinuedMetricResidualSource_le hd0 hd hα1 t hs0 hs.2)
    rw [sourceScaledHolderNorm_smul, abs_of_nonneg (sq_nonneg s)]
    refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg s)).trans ?_
    calc _ = s * (32 * Real.exp 8 * logPoleFullFlatResidualBudget hα1) := by field_simp
      _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hs.2 hN
      _ ≤ _ := by rw [one_mul]; exact hle

/-- **Height norm of the correction in the monopole of a half centre**, on the sheet with all holes. -/
theorem logPoleCorrection_sheet_height {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ C g : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hC : 1 ≤ C) (hg : 0 < g) (hg1 : g ≤ 1) :
    ∃ (B1 : ℝ) (n1 : ℕ), 1 ≤ B1 ∧ ∀ {E : ℝ}, 1 ≤ E → ∀ e : ℕ, ∃ (B : ℝ) (n : ℕ), 1 ≤ B ∧ ∀ {ι : Type*} {d R : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (τ c Sh : ι → ℝ)
      (hτ : ∀ j, filledDoublingA d ≤ τ j), (∀ j, τ j ≤ filledDoublingT d + 1) →
      (∀ i j, i ≠ j → ∀ p, g ≤ holeDist (τ i) (c i) p + holeDist (τ j) (c j) p) → ∀ (hR : 0 < R) (hR1 : R ≤ 1),
      1 / |d| ≤ C * (1 + |Real.log R|) → ∀ i, τ i = filledDoublingA d →
      ∀ k : ℕ, B1 * (1 + |Real.log R|) ^ n1 ≤ Real.exp (5 * k) → Real.exp (5 * k) ≤ E * (1 + |Real.log R|) ^ e →
        ∀ κ : ι → ℝ, κ i = stripRadius d (τ i) k → (∀ j, κ j ≤ g / 4) →
          SheetHeightBound α δ (filledDoublingA d) τ c Sh κ (filledDoublingT d + 12)
            (logPoleNativeFilledCorrection hd0 hd hα hα1 hδ hδ1 ⟨τ i, hτ i⟩ (c i) hR hR1) (B * (1 + |Real.log R|) ^ n) := by
  have hE := logPoleSourceSize_pos (α := α) hα1.le
  obtain ⟨B1, n1, hB1, h⟩ := holeSourceField_sheet_height hα hα1 hδ hδ1 hC hg hg1
  refine ⟨B1, n1, hB1, fun {E} hE' e => ?_⟩
  obtain ⟨B, n, hB, h⟩ := h hE' e
  refine ⟨B * (1 + logPoleSourceSize hα1.le), n, one_le_mul_of_one_le_of_one_le hB (by linarith), ?_⟩
  intro ι d R hd0 hd τ c Sh hτ hT hgap hR hR1 hdY i hi k hk1 hk2 κ hκ hκg
  have hBY : 0 ≤ B * (1 + |Real.log R|) ^ n := mul_nonneg (zero_le_one.trans hB) (by positivity)
  refine (h hd0 hd τ c Sh hτ hT hgap hR hR1 hdY hE i (Or.inl hi) _
    (logPoleCompactMetricResidual_isAnnularHoleSource hd0.le hd hα1.le ⟨τ i, hτ i⟩ (c i) hi hR hR1) k hk1 hk2 κ hκ hκg).mono ?_
  calc _ ≤ B * (1 + |Real.log R|) ^ n * (1 + logPoleSourceSize hα1.le) := mul_le_mul_of_nonneg_left (by linarith) hBY
    _ = _ := by ring

end Steklov.Realization.Analytic
