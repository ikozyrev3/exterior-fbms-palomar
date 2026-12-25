module

public import SteklovLean.Realization.Analytic.CylinderLogIntegrability

@[expose] public section

/-! The literal normalized full Green kernel is integrable against bounded
measurable sources on finite end strips, with angular length measure.
No identification with the PDE inverse is assumed. -/
noncomputable section
namespace Steklov.Realization.Analytic
open MeasureTheory Set

theorem integrableOn_filledDoublingFullGreenKernel_strip {d t b : ℝ}
    (hd0 : FilledPole d) (hd : d≤1/2) (ht : filledDoublingA d≤t) (hb : filledDoublingA d≤b)
    (θ : AddCircle (2*Real.pi)) :
    IntegrableOn (fun p : ℝ×AddCircle (2*Real.pi) =>
      filledFullGreenKernel (filledDoublingC d) d (filledDoublingA d) t p.1 θ p.2)
      ((Icc (filledDoublingA d) b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi))))
      ((volume : Measure ℝ).prod volume) := by
  let B := 15+2/|d|+(b-filledDoublingA d)+
    2*((∑' n : ℕ, 14/((n+2 : ℕ) : ℝ)^2)+Real.log (Real.exp 1+Real.pi)+Real.log 2+1)
  have hc : IntegrableOn (fun _ : ℝ×AddCircle (2*Real.pi) => B)
      ((Icc (filledDoublingA d) b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi))))
      ((volume : Measure ℝ).prod volume) := by
    exact integrableOn_const (by
      rw [Measure.prod_prod,Real.volume_Icc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
  have hlog := integrableOn_cylinder_log_distance t (filledDoublingA d) b hb θ
  have hmajor := (hc.add (hlog.const_mul 2)).div_const (2*Real.pi)
  apply hmajor.mono' (measurable_filledFullGreenKernel_source _ _ _ _ θ).aestronglyMeasurable
  filter_upwards [ae_restrict_of_ae (ae_cylinder_radial_ne_length t),
    ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with p hp hmem
  rw [Real.norm_eq_abs]
  have hk := abs_filledDoublingFullGreenKernel_source_strip_bound hd0 hd ht hmem.1.1
    (L := b-filledDoublingA d) (by linarith [hmem.1.2]) (Ne.symm hp) θ p.2
  convert hk using 1 <;> dsimp [B] <;> ring

theorem integrableOn_filledDoublingGreen_mul_bounded_source {d t b Q : ℝ}
    (hd0 : FilledPole d) (hd : d≤1/2) (ht : filledDoublingA d≤t) (hb : filledDoublingA d≤b)
    (θ : AddCircle (2*Real.pi)) (q : ℝ×AddCircle (2*Real.pi) → ℝ)
    (hq : Measurable q)
    (hQ : ∀ p∈((Icc (filledDoublingA d) b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi)))), |q p|≤Q) :
    IntegrableOn (fun p : ℝ×AddCircle (2*Real.pi) =>
      filledFullGreenKernel (filledDoublingC d) d (filledDoublingA d) t p.1 θ p.2*q p)
      ((Icc (filledDoublingA d) b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi))))
      ((volume : Measure ℝ).prod volume) := by
  have hk := integrableOn_filledDoublingFullGreenKernel_strip hd0 hd ht hb θ
  apply (hk.norm.const_mul Q).mono'
    (((measurable_filledFullGreenKernel_source _ _ _ _ θ).mul hq).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with p hp
  simp only [Pi.mul_apply]
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hQ p hp)
    (abs_nonneg (filledFullGreenKernel (filledDoublingC d) d (filledDoublingA d) t p.1 θ p.2))


end Steklov.Realization.Analytic
