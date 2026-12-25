module

public import SteklovLean.Realization.Analytic.FilledDoublingCentreAreaDensity

@[expose] public section

/-! The parametrized area measure in actual physical centre coordinates.
No global quotient-area identification is assumed. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Neck Set MeasureTheory

def filledDoublingPhysicalAreaWeight {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (t0 θ0 : ℝ) (z : ℂ) : ℝ≥0 :=
  ⟨filledDoublingCentreAreaDensity d (filledDoublingScale d t0) (t0,θ0) (Complex.equivRealProdCLM z),
    (filledDoublingCentreAreaDensity_pos hd0 hd (filledDoublingScale_pos_all hd0 hd t0) _ _).le⟩

theorem filledDoublingPhysicalAreaWeight_formula {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (t0 θ0 : ℝ) (z : ℂ) :
    (filledDoublingPhysicalAreaWeight hd0 hd t0 θ0 z : ℝ)=
      (filledDoublingScale d (t0+z.re/filledDoublingScale d t0))^2/(filledDoublingScale d t0)^2 :=
  filledDoublingCentreAreaDensity_formula (filledDoublingScale_pos_all hd0 hd t0) _ _

theorem continuous_filledDoublingPhysicalAreaWeight {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (t0 θ0 : ℝ) :
    Continuous (filledDoublingPhysicalAreaWeight hd0 hd t0 θ0) := by
  apply Continuous.subtype_mk
  exact (filledDoublingCentreAreaDensity_continuous (filledDoublingScale_pos_all hd0 hd t0) (t0,θ0)).comp
    Complex.equivRealProdCLM.continuous

theorem filledDoublingPhysicalAreaWeight_le {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (θ0 : ℝ) {z : ℂ} (hz : ‖z‖≤2) :
    (filledDoublingPhysicalAreaWeight hd0 hd t.val θ0 z : ℝ)≤Real.exp 8 := by
  have hk := filledDoublingScale_pos hd0 hd t.property
  have hkhalf := (filledDoublingC_lower hd).trans (filledDoublingScale_lower hd0 hd t.property)
  have ht : |(t.val+z.re/filledDoublingScale d t.val)-t.val|≤4 := by
    rw [add_sub_cancel_left,abs_div,abs_of_pos hk]
    apply (div_le_iff₀ hk).mpr
    have h := (Complex.abs_re_le_norm z).trans hz
    linarith
  have hm := (filledDoubling_metric_patch_comparison hd0 hd ht).1
  rw [filledDoublingPhysicalAreaWeight_formula]
  apply (div_le_iff₀ (sq_pos_of_pos hk)).mpr
  simpa only [show (2:ℝ)*4=8 by norm_num] using hm

def filledDoublingPhysicalAreaMeasure {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (t0 θ0 : ℝ) : Measure ℂ :=
  volume.withDensity (fun z => filledDoublingPhysicalAreaWeight hd0 hd t0 θ0 z)

theorem filledDoublingPhysicalAreaMeasure_integral {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (t0 θ0 : ℝ) {S : Set ℂ} (hS : MeasurableSet S) (F : ℂ → ℝ) :
    (∫ z in S, F z ∂filledDoublingPhysicalAreaMeasure hd0 hd t0 θ0)=
      ∫ z in S, (filledDoublingPhysicalAreaWeight hd0 hd t0 θ0 z : ℝ)*F z ∂volume := by
  unfold filledDoublingPhysicalAreaMeasure
  rw [restrict_withDensity hS,integral_withDensity_eq_integral_smul
    (continuous_filledDoublingPhysicalAreaWeight hd0 hd t0 θ0).measurable]
  rfl

theorem filledDoublingPhysicalAreaMeasure_integrable_iff {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (t0 θ0 : ℝ) {S : Set ℂ} (hS : MeasurableSet S) (F : ℂ → ℝ) :
    IntegrableOn F S (filledDoublingPhysicalAreaMeasure hd0 hd t0 θ0) ↔
      IntegrableOn (fun z => (filledDoublingPhysicalAreaWeight hd0 hd t0 θ0 z : ℝ)*F z) S volume := by
  unfold IntegrableOn filledDoublingPhysicalAreaMeasure
  rw [restrict_withDensity hS]
  exact integrable_withDensity_iff_integrable_smul
    (continuous_filledDoublingPhysicalAreaWeight hd0 hd t0 θ0).measurable

end Steklov.Realization.Analytic
