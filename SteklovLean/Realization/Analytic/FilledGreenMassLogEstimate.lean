module

public import SteklovLean.Realization.Analytic.FilledGreenStripIntegrability

@[expose] public section

/-! A quantitative bound for the actual normalized Green convolution by
source L1 mass and logarithmic potential, using angular length measure.
Identification with the PDE inverse remains separate. -/
noncomputable section
namespace Steklov.Realization.Analytic
open MeasureTheory Set

def filledGreenStripMassCoefficient (d b : ℝ) : ℝ :=
  15+2/|d|+(b-filledDoublingA d)+
    2*((∑' n : ℕ, 14/((n+2 : ℕ) : ℝ)^2)+Real.log (Real.exp 1+Real.pi)+Real.log 2+1)

theorem integrableOn_strip_source_mass_and_log {a b t Q : ℝ} (hab : a≤b)
    (θ : AddCircle (2*Real.pi)) (q : ℝ×AddCircle (2*Real.pi) → ℝ) (hq : Measurable q)
    (hQ : ∀ p∈((Icc a b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi)))), |q p|≤Q) :
    IntegrableOn (fun p => |q p|) ((Icc a b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi))))
      ((volume : Measure ℝ).prod volume) ∧
    IntegrableOn (fun p => |Real.log (dist (t,θ) p)| *|q p|)
      ((Icc a b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi)))) ((volume : Measure ℝ).prod volume) := by
  have hbound : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure (AddCircle (2*Real.pi)))).restrict
      ((Icc a b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi)))), ‖|q p|‖≤Q := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with p hp
    simpa only [Real.norm_eq_abs,abs_abs] using hQ p hp
  have hconst : IntegrableOn (fun _ : ℝ×AddCircle (2*Real.pi) => (1 : ℝ))
      ((Icc a b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi)))) ((volume : Measure ℝ).prod volume) := by
    exact integrableOn_const (by
      rw [Measure.prod_prod,Real.volume_Icc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
  have hm := hconst.mul_bdd hq.norm.aestronglyMeasurable hbound
  have hp := (integrableOn_cylinder_log_distance t a b hab θ).mul_bdd hq.norm.aestronglyMeasurable hbound
  exact ⟨by simpa only [IntegrableOn,one_mul,Real.norm_eq_abs] using hm,hp⟩

theorem abs_filledDoublingGreen_strip_mass_log_pointwise {d t b : ℝ}
    (hd0 : FilledPole d) (hd : d≤1/2) (ht : filledDoublingA d≤t)
    (θ : AddCircle (2*Real.pi)) (p : ℝ×AddCircle (2*Real.pi))
    (hp : p∈((Icc (filledDoublingA d) b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi)))))
    (hne : t≠p.1) :
    |filledFullGreenKernel (filledDoublingC d) d (filledDoublingA d) t p.1 θ p.2|≤
      (filledGreenStripMassCoefficient d b+2*|Real.log (dist (t,θ) p)|)/(2*Real.pi) := by
  have hk := abs_filledDoublingFullGreenKernel_source_strip_bound hd0 hd ht hp.1.1
    (L := b-filledDoublingA d) (by linarith [hp.1.2]) hne θ p.2
  convert hk using 1 <;> unfold filledGreenStripMassCoefficient <;> ring

theorem filledDoublingGreen_strip_convolution_mass_log_bound {d t b Q : ℝ}
    (hd0 : FilledPole d) (hd : d≤1/2) (ht : filledDoublingA d≤t) (hb : filledDoublingA d≤b)
    (θ : AddCircle (2*Real.pi)) (q : ℝ×AddCircle (2*Real.pi) → ℝ) (hq : Measurable q)
    (hQ : ∀ p∈((Icc (filledDoublingA d) b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi)))), |q p|≤Q) :
    let S := (Icc (filledDoublingA d) b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi)))
    let μ := (volume : Measure ℝ).prod (volume : Measure (AddCircle (2*Real.pi)))
    |∫ p in S, filledFullGreenKernel (filledDoublingC d) d (filledDoublingA d) t p.1 θ p.2*q p ∂μ|≤
      (filledGreenStripMassCoefficient d b*(∫ p in S, |q p| ∂μ)+
        2*(∫ p in S, |Real.log (dist (t,θ) p)| *|q p| ∂μ))/(2*Real.pi) := by
  dsimp only
  obtain ⟨hm,hp⟩ := integrableOn_strip_source_mass_and_log hb θ q hq hQ
  have hk := integrableOn_filledDoublingGreen_mul_bounded_source hd0 hd ht hb θ q hq hQ
  have hmajor := ((hm.const_mul (filledGreenStripMassCoefficient d b)).add (hp.const_mul 2)).div_const (2*Real.pi)
  have hint := integral_mono_ae hk.norm hmajor (by
    filter_upwards [ae_restrict_of_ae (ae_cylinder_radial_ne_length t),
      ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with p hne hmem
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs,abs_mul]
    have he := mul_le_mul_of_nonneg_right
      (abs_filledDoublingGreen_strip_mass_log_pointwise hd0 hd ht θ p hmem (Ne.symm hne)) (abs_nonneg (q p))
    convert he using 1 <;> ring)
  have hn := norm_integral_le_integral_norm
    (μ := (((volume : Measure ℝ).prod (volume : Measure (AddCircle (2*Real.pi)))).restrict
      ((Icc (filledDoublingA d) b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi))))))
    (fun p : ℝ×AddCircle (2*Real.pi) => filledFullGreenKernel (filledDoublingC d) d (filledDoublingA d) t p.1 θ p.2*q p)
  rw [Real.norm_eq_abs] at hn
  have hfinal := hn.trans hint
  rw [integral_div] at hfinal
  simp only [Pi.add_apply] at hfinal
  rw [integral_add (hm.const_mul _) (hp.const_mul _),integral_const_mul,integral_const_mul] at hfinal
  exact hfinal

theorem filledGreenStripMassCoefficient_nonneg {d b : ℝ} (_hd : FilledPole d)
    (hb : filledDoublingA d≤b) : 0≤filledGreenStripMassCoefficient d b := by
  have hsum : 0≤∑' n : ℕ, 14/((n+2 : ℕ) : ℝ)^2 := tsum_nonneg (fun _ => by positivity)
  have hC : 0≤Real.log (Real.exp 1+Real.pi) := Real.log_nonneg
    (by linarith [Real.add_one_le_exp (1 : ℝ),Real.pi_pos])
  have htwo : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  unfold filledGreenStripMassCoefficient
  positivity

theorem filledDoublingGreen_strip_convolution_of_mass_log_bounds {d t b Q M P : ℝ}
    (hd0 : FilledPole d) (hd : d≤1/2) (ht : filledDoublingA d≤t) (hb : filledDoublingA d≤b)
    (θ : AddCircle (2*Real.pi)) (q : ℝ×AddCircle (2*Real.pi) → ℝ) (hq : Measurable q)
    (hQ : ∀ p∈((Icc (filledDoublingA d) b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi)))), |q p|≤Q)
    (hm : (∫ p in (Icc (filledDoublingA d) b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi))),
      |q p| ∂(volume : Measure ℝ).prod volume)≤M)
    (hp : (∫ p in (Icc (filledDoublingA d) b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi))),
      |Real.log (dist (t,θ) p)| *|q p| ∂(volume : Measure ℝ).prod volume)≤P) :
    |∫ p in (Icc (filledDoublingA d) b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi))),
      filledFullGreenKernel (filledDoublingC d) d (filledDoublingA d) t p.1 θ p.2*q p
        ∂(volume : Measure ℝ).prod volume|≤
      (filledGreenStripMassCoefficient d b*M+2*P)/(2*Real.pi) := by
  apply (filledDoublingGreen_strip_convolution_mass_log_bound hd0 hd ht hb θ q hq hQ).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact add_le_add (mul_le_mul_of_nonneg_left hm (filledGreenStripMassCoefficient_nonneg hd0 hb))
    (mul_le_mul_of_nonneg_left hp (by norm_num))


end Steklov.Realization.Analytic
