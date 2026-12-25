module

public import SteklovLean.Realization.Analytic.FilledFieldSum
public import SteklovLean.Realization.Analytic.FilledNativeCorrectionValue
public import SteklovLean.Realization.Analytic.SheetCutGreen

@[expose] public section

/-! Nonnegative test sources on the filled sheet and their potentials, written with the Green kernel. -/

noncomputable section
open Filter Set Topology MeasureTheory
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder

local instance localInstance_084e69b4_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- An integral over a strip of the cylinder as an integral over a box. -/
theorem strip_integral_eq_box {a b : ℝ} {F : ℝ × AddCircle (2 * Real.pi) → ℝ} (hF : Measurable F) :
    ∫ x in Icc a b ×ˢ (univ : Set (AddCircle (2 * Real.pi))), F x ∂(volume : Measure ℝ).prod volume =
      ∫ y in Ioc a b ×ˢ Ioc 0 (2 * Real.pi), F (y.1, (y.2 : AddCircle (2 * Real.pi))) := by
  have h1 : MeasurePreserving (fun θ : ℝ => (θ : AddCircle (2 * Real.pi))) (volume.restrict (Ioc 0 (2 * Real.pi))) volume := by
    have h := AddCircle.measurePreserving_mk (2 * Real.pi) 0
    rwa [zero_add] at h
  have h2 : MeasurePreserving (id : ℝ → ℝ) (volume.restrict (Ioc a b)) (volume.restrict (Icc a b)) := by
    rw [Measure.restrict_congr_set (Ioc_ae_eq_Icc (a := a) (b := b))]
    exact MeasurePreserving.id _
  have h3 := h2.prod h1
  rw [← Measure.prod_restrict, Measure.restrict_univ, ← h3.map_eq, integral_map h3.measurable.aemeasurable
    hF.aestronglyMeasurable, Measure.prod_restrict]
  rfl

/-- A continuous nonnegative function with integral zero over a box vanishes on the closed box. -/
theorem eq_zero_of_box_integral_zero {a T : ℝ} (haT : a < T) {h : ℝ × ℝ → ℝ} (hc : ContinuousOn h {y | a ≤ y.1})
    (hn : ∀ y : ℝ × ℝ, a ≤ y.1 → 0 ≤ h y) (h0 : ∫ y in Ioc a T ×ˢ Ioc 0 (2 * Real.pi), h y = 0) {p : ℝ × ℝ}
    (hp : p ∈ Icc a T ×ˢ Icc 0 (2 * Real.pi)) : h p = 0 := by
  have hpi := Real.pi_pos
  have hint := (box_integral (T := T) (L := 2 * Real.pi) haT.le (by positivity) hc).1
  have hms : MeasurableSet (Ioc a T ×ˢ Ioc 0 (2 * Real.pi)) := measurableSet_Ioc.prod measurableSet_Ioc
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
    ((ae_restrict_mem hms).mono fun y hy => hn y hy.1.1.le) hint).mp h0
  have hsets : (Ioc a T ×ˢ Ioc 0 (2 * Real.pi) : Set (ℝ × ℝ)) =ᵐ[volume] (Icc a T ×ˢ Icc 0 (2 * Real.pi) : Set (ℝ × ℝ)) :=
    Measure.set_prod_ae_eq Ioc_ae_eq_Icc Ioc_ae_eq_Icc
  rw [Measure.restrict_congr_set hsets] at hae
  exact Measure.eqOn_of_ae_eq hae (hc.mono fun y (hy : y ∈ Icc a T ×ˢ Icc 0 (2 * Real.pi)) => hy.1.1) continuousOn_const (by
    rw [interior_prod_eq, interior_Icc, interior_Icc, closure_prod_eq, closure_Ioo haT.ne, closure_Ioo (by positivity)]) hp

/-- **Test potentials.** For every point `p` of the closed sheet and `η > 0` there are a continuous source `P ≥ 0`, positive
at `p` and supported within `η` of `p`, and the solution `v` of `𝓛 v = P` on the filled sheet; its values are the integrals of
`P` against the Green kernel. -/
theorem exists_test_potential {d : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) {p : ℝ × ℝ} (hp : filledDoublingA d ≤ p.1) {η : ℝ}
    (hη : 0 < η) :
    ∃ (P : FilledCylinder (filledDoublingA d) → ℝ) (v : ℝ × ℝ → ℝ), Continuous P ∧ (∀ x, 0 ≤ P x) ∧
      0 < P (sheetJetPoint (filledDoublingA d) p) ∧
      (∀ y : ℝ × ℝ, filledDoublingA d ≤ y.1 → P (sheetJetPoint (filledDoublingA d) y) ≠ 0 →
        ∃ n : ℤ, |y.1 - p.1| < η ∧ |y.2 + n * (2 * Real.pi) - p.2| < η) ∧
      (∀ y : ℝ × ℝ, p.1 + 8 ≤ y.1 → P (sheetJetPoint (filledDoublingA d) y) = 0) ∧
      IsFilledField hd0.le hd v (fun y => (filledDoublingScale d y.1) ^ 2 * P (sheetJetPoint (filledDoublingA d) y)) ∧
      ∀ y : ℝ × ℝ, filledDoublingA d ≤ y.1 → ∀ T, p.1 + 8 ≤ T → v y = filledDoublingArticleOmega d y *
        ∫ x in Ioc (filledDoublingA d) T ×ˢ Ioc 0 (2 * Real.pi),
          filledFullGreenKernel (filledDoublingC d) d (filledDoublingA d) y.1 x.1 (y.2 : AddCircle (2 * Real.pi)) x.2 *
            (filledNativeToCylinderFactor d x.1 * P (sheetJetPoint (filledDoublingA d) x)) := by
  set a := filledDoublingA d with ha
  let t0 : Ici a := ⟨p.1, hp⟩
  have hk : 1 / 2 ≤ filledDoublingScale d p.1 := filledDoublingScale_ge_half hd0.le hd hp
  have hk0 : 0 < filledDoublingScale d p.1 := by linarith
  let r := min (1 / 2) (filledDoublingScale d p.1 * η / 4)
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  have hr1 : r ≤ 1 / 2 := min_le_left _ _
  have hr2 : 4 * r ≤ filledDoublingScale d p.1 * η := by
    have := min_le_right (1 / 2) (filledDoublingScale d p.1 * η / 4)
    linarith
  let α : ℝ≥0 := 1 / 2
  have hα : 0 < (α : ℝ) := by norm_num [α]
  have hα1 : (α : ℝ) < 1 := by norm_num [α]
  have hδ : (0 : ℝ) < 1 / 2 := by norm_num
  have hδ1 : (1 / 2 : ℝ) < 1 := by norm_num
  let q : Source ℂ α := holeCompactCutoffSource hr hα1.le
  have hq4 (z : ℂ) (hz : 4 ≤ ‖z‖) : values q z = 0 := holeCompactCutoffSource_zero hr hα1.le (by linarith)
  have hq0 (z : ℂ) : 0 ≤ values q z := by
    change 0 ≤ filledRadialCutoffProfile (‖z‖ / (2 * r))
    exact filledRadialCutoffProfile.nonneg
  let P := filledPhysicalPeriodizedForcing t0 p.2 q
  have hsum (y : ℝ × ℝ) := filledPhysicalPeriodizedForcing_real t0 (halfLineRetraction a y.1) p.2 y.2 q
  have hP0 (x : FilledCylinder a) : 0 ≤ P x := by
    obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective x.2
    have e : x = (x.1, (θ : AddCircle (2 * Real.pi))) := Prod.ext rfl hθ.symm
    rw [e]
    refine le_of_le_of_eq ?_ (filledPhysicalPeriodizedForcing_real t0 x.1 p.2 θ q).symm
    exact tsum_nonneg fun n => hq0 _
  have hPp : 0 < P (sheetJetPoint a p) := by
    refine lt_of_lt_of_eq ?_ (hsum p).symm
    refine lt_of_lt_of_le ?_ ((filledPhysicalPeriodizedForcing_summable hd0.le hd t0 (halfLineRetraction a p.1) p.2 p.2 q hq4).le_tsum
      0 fun n _ => hq0 _)
    have hz : ((⟨filledDoublingScale d t0.val * ((halfLineRetraction a p.1).val - t0.val),
        filledDoublingScale d t0.val * (p.2 - p.2)⟩ : ℂ) +
        ((((0 : ℤ) : ℝ) * (2 * Real.pi * filledDoublingScale d t0.val) : ℝ) : ℂ) * Complex.I) = 0 := by
      rw [halfLineRetraction_eq hp]
      apply Complex.ext <;> simp [t0]
    rw [hz]
    refine lt_of_lt_of_eq one_pos (holeCompactCutoffSource_one hr hα1.le ?_).symm
    rw [norm_zero]
    positivity
  have hPs (y : ℝ × ℝ) (hy : a ≤ y.1) (hne' : P (sheetJetPoint a y) ≠ 0) :
      ∃ n : ℤ, |y.1 - p.1| < η ∧ |y.2 + n * (2 * Real.pi) - p.2| < η := by
    have hex : ∃ n : ℤ, values q ((⟨filledDoublingScale d t0.val * ((halfLineRetraction a y.1).val - t0.val),
        filledDoublingScale d t0.val * (y.2 - p.2)⟩ : ℂ) +
        (((n : ℝ) * (2 * Real.pi * filledDoublingScale d t0.val) : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      by_contra hn
      push_neg at hn
      refine hne' ((hsum y).trans ?_)
      rw [tsum_congr hn, tsum_zero]
    obtain ⟨n, hn⟩ := hex
    have hnorm := not_le.mp fun h => hn (holeCompactCutoffSource_zero hr hα1.le h)
    rw [halfLineRetraction_eq hy] at hnorm
    have h1 := (Complex.abs_re_le_norm _).trans_lt hnorm
    have h2 := (Complex.abs_im_le_norm _).trans_lt hnorm
    have e1 : ((⟨filledDoublingScale d t0.val * (y.1 - t0.val), filledDoublingScale d t0.val * (y.2 - p.2)⟩ : ℂ) +
        (((n : ℝ) * (2 * Real.pi * filledDoublingScale d t0.val) : ℝ) : ℂ) * Complex.I).re =
        filledDoublingScale d p.1 * (y.1 - p.1) := by simp [t0]
    have e2 : ((⟨filledDoublingScale d t0.val * (y.1 - t0.val), filledDoublingScale d t0.val * (y.2 - p.2)⟩ : ℂ) +
        (((n : ℝ) * (2 * Real.pi * filledDoublingScale d t0.val) : ℝ) : ℂ) * Complex.I).im =
        filledDoublingScale d p.1 * (y.2 + n * (2 * Real.pi) - p.2) := by
      simp [t0]
      ring
    rw [e1, abs_mul, abs_of_pos hk0] at h1
    rw [e2, abs_mul, abs_of_pos hk0] at h2
    exact ⟨n, lt_of_mul_lt_mul_left (h1.trans_le hr2) hk0.le, lt_of_mul_lt_mul_left (h2.trans_le hr2) hk0.le⟩
  have hPfar (y : ℝ × ℝ) (hy : p.1 + 8 ≤ y.1) : P (sheetJetPoint a y) = 0 :=
    filledPhysicalPeriodizedForcing_zero_far hd0.le hd t0 p.2 q hq4 _ (by
      change p.1 + 8 ≤ (halfLineRetraction a y.1).val
      rw [halfLineRetraction_eq (by linarith)]
      exact hy)
  obtain ⟨G, hG, -⟩ := exists_filledPeriodizedCylinderForcingSource (δ := 1 / 2) hd0.le hd hα1.le t0 p.2 q hq4
  have hPc : Continuous P := continuous_filledPhysicalPeriodizedForcing hd0.le hd t0 p.2 q hq4
  have hfac (s : ℝ) : filledNativeToCylinderFactor d s ≠ 0 :=
    (mul_pos (pow_pos (filledDoublingScale_pos_all hd0.le hd s) 2) (Real.exp_pos _)).ne'
  refine ⟨P, farSourceField hd0 hd hα hα1 hδ hδ1 G, hPc, hP0, hPp, hPs, hPfar, ?_, ?_⟩
  · have h := farSourceField_isFilledField hd0 hd hα hα1 hδ hδ1 G
    have e : (fun y : ℝ × ℝ => (filledDoublingScale d y.1) ^ 2 * (Real.exp (-(1 / 2) * (sheetJetPoint a y).1.val) *
        values G (sheetJetPoint a y) / filledNativeToCylinderFactor d (sheetJetPoint a y).1.val)) =
        fun y => (filledDoublingScale d y.1) ^ 2 * P (sheetJetPoint a y) := by
      funext y
      rw [hG, ← mul_assoc, ← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul,
        mul_div_cancel_left₀ _ (hfac _)]
    rw [← e]
    exact h
  · intro y hy T hT
    have hv := (filledDoublingInverseCLM_spec hd0 hd hα hα1 hδ hδ1 G).1 ((⟨y.1, hy⟩ : Ici a), (y.2 : AddCircle (2 * Real.pi)))
    have hsupp : ∀ s : ℝ, T < s → ∀ φ, filledCylinderPhysicalSource (1 / 2) G s φ = 0 := fun s hs φ =>
      filledPeriodizedCylinderForcing_physicalSource_zero_far hd0.le hd t0 p.2 q hq4 G hG s (hT.trans_lt hs) φ
    have hg := filledDoublingCandidate_eq_green_strip_integral hd0 hd hδ hα G (b := T) (by linarith) hsupp
      ((⟨y.1, hy⟩ : Ici a), (y.2 : AddCircle (2 * Real.pi)))
    have hm : Measurable (fun x : ℝ × AddCircle (2 * Real.pi) => filledFullGreenKernel (filledDoublingC d) d (filledDoublingA d)
        y.1 x.1 (y.2 : AddCircle (2 * Real.pi)) x.2 * filledCylinderPhysicalSource (1 / 2) G x.1 x.2) :=
      (measurable_filledFullGreenKernel_source _ _ _ _ _).mul (continuous_filledCylinderPhysicalSource G).measurable
    change filledNativeOmegaCorrection hd hα1.le hδ.le hδ1.le _ _ y = _
    rw [filledNativeOmegaCorrection_value hd hα1.le hδ.le hδ1.le _ _ y hy, hv, ← hg]
    refine congrArg (_ * ·) ((strip_integral_eq_box hm).trans ?_)
    refine (setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) fun x hx => ?_)
    have e : (((⟨x.1, hx.1.1.le⟩ : Ici a), (x.2 : AddCircle (2 * Real.pi))) : FilledCylinder a) = sheetJetPoint a x :=
      Prod.ext (Subtype.ext (halfLineRetraction_eq hx.1.1.le).symm) rfl
    dsimp only
    rw [filledPeriodizedCylinderForcing_physicalSource t0 p.2 q G hG hx.1.1.le, e]

end Steklov.Realization.Analytic
