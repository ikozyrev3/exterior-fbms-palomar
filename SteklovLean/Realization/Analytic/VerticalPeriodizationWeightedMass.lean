module

public import SteklovLean.Realization.Analytic.VerticalPeriodizationMass

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic.Holder
end Steklov.Realization.Analytic.Holder

@[expose] public section

/-! Measurable nonnegative periodic weights, including singular kernel weights,
can be carried through actual finite periodization. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Holder Set MeasureTheory

theorem verticalPeriodization_strip_weighted_mass_le {L : ℝ} (hL : 3≤L)
    (f : ℂ → ℝ) (hc : Continuous f) (hf : ∀ z, 4≤‖z‖ → f z=0)
    (S : Set ℂ) (hS : MeasurableSet S)
    (hshift : ∀ (n : ℤ) (z : ℂ), z+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I∈S ↔ z∈S)
    (w : ℂ → ℝ) (hw : Measurable w) (hw0 : ∀ z, 0≤w z)
    (hwi : ∀ (n : ℤ) (z : ℂ), w (z+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)=w z)
    (hi : IntegrableOn (fun z => w z*|f z|) S volume) :
    let D := {z : ℂ | z∈S ∧ 0≤z.im ∧ z.im≤L}
    IntegrableOn (fun z => w z*|verticalPeriodization L f z|) D volume ∧
      (∫ z in D, w z*|verticalPeriodization L f z| ∂volume)≤4*(∫ z in S, w z*|f z| ∂volume) := by
  let D := {z : ℂ | z∈S ∧ 0≤z.im ∧ z.im≤L}
  have hD : MeasurableSet D := hS.inter
    ((measurableSet_le measurable_const Complex.continuous_im.measurable).inter
      (measurableSet_le Complex.continuous_im.measurable measurable_const))
  have hsub : D⊆S := fun z hz => hz.1
  have htermS (n : ℤ) : IntegrableOn
      (fun z => w z*|f (z+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)|) S volume :=
by
    have h := complex_domain_shift_integrable hS _ (hshift n) _ hi
    simpa only [hwi] using h
  have htermD (n : ℤ) := (htermS n).mono_set hsub
  have hsum := integrable_finsetSum (Finset.Icc (-2 : ℤ) 1)
    (fun n _ => htermD n)
  have hpoint (z : ℂ) (hz : z∈D) : w z*|verticalPeriodization L f z|≤
      ∑ n∈Finset.Icc (-2 : ℤ) 1, w z*|f (z+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)| := by
    rw [verticalPeriodization_strip_sum hL f hf z (by linarith [hz.2.1]) (by linarith [hz.2.2])]
    exact (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (hw0 z)).trans_eq
      (Finset.mul_sum _ _ _ )
  have hp : IntegrableOn (fun z => w z*|verticalPeriodization L f z|) D volume := by
    apply hsum.mono' (hw.mul (continuous_verticalPeriodization (by linarith : 0<L) f hc hf).abs.measurable).aestronglyMeasurable
    filter_upwards [ae_restrict_mem hD] with z hz
    simp only [Pi.mul_apply]
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hw0 z) (abs_nonneg _))]
    exact hpoint z hz
  refine ⟨hp,?_⟩
  have hInt := integral_mono_ae hp hsum (by
    filter_upwards [ae_restrict_mem hD] with z hz
    exact hpoint z hz)
  rw [integral_finsetSum _ (fun n _ => htermD n)] at hInt
  have hb (n : ℤ) : (∫ z in D, w z*|f (z+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)| ∂volume)≤
      ∫ z in S, w z*|f z| ∂volume := by
    have hm := setIntegral_mono_set (htermS n)
      (Filter.Eventually.of_forall (fun z => mul_nonneg (hw0 z) (abs_nonneg (f (z+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)))))
      (Filter.Eventually.of_forall hsub)
    have he : (fun z => w z*|f (z+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)|)=
        (fun z => w (z+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)*|f (z+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)|) := by
      simp only [hwi]
    rw [he,complex_domain_shift_integral hS _ (hshift n) (fun z => w z*|f z|)] at hm
    simp only [hwi] at hm
    exact hm
  apply hInt.trans
  calc
    _ ≤ ∑ n∈Finset.Icc (-2 : ℤ) 1, (∫ z in S, w z*|f z| ∂volume) :=
      Finset.sum_le_sum (fun n _ => hb n)
    _ = _ := by
      rw [Finset.sum_const,show (Finset.Icc (-2 : ℤ) 1).card=4 by decide]
      simp only [nsmul_eq_mul,Nat.cast_ofNat]

end Steklov.Realization.Analytic
