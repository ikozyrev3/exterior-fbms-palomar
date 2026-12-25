module

public import SteklovLean.Realization.Analytic.FilledGreenMeasurability

@[expose] public section

/-! Genuine logarithmic-distance integrability on bounded cylinder strips,
for Lebesgue radial measure and angular length measure. -/
noncomputable section
namespace Steklov.Realization.Analytic
open MeasureTheory Set

theorem cylinder_strip_distance_upper (t a b : ℝ) (θ φ : AddCircle (2*Real.pi))
    {s : ℝ} (hs : s∈Icc a b) :
    dist (t,θ) (s,φ)≤1+|t|+|a|+|b|+Real.pi := by
  rw [Prod.dist_eq,Real.dist_eq]
  have hsa : |s|≤|a|+|b| := abs_le.mpr ⟨by linarith [hs.1,neg_abs_le a,abs_nonneg b],by linarith [hs.2,le_abs_self b,abs_nonneg a]⟩
  have hr := abs_sub t s
  have hθ : dist θ φ≤Real.pi := by
    rw [dist_eq_norm]
    have h := AddCircle.norm_le_half_period (2*Real.pi) (x := θ-φ) (by positivity : 2*Real.pi≠0)
    simpa only [abs_of_pos (by positivity : 0<2*Real.pi),mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ)≠0)] using h
  apply max_le <;> linarith [abs_nonneg t,abs_nonneg a,abs_nonneg b,Real.pi_pos]

theorem abs_log_le_radial_majorant {x y C : ℝ} (hy : 0<y) (hyx : y≤x)
    (hC : 1≤C) (hxC : x≤C) :
    |Real.log x|≤|Real.log y|+Real.log C := by
  have hx := hy.trans_le hyx
  have hl := Real.log_le_log hy hyx
  have hu := Real.log_le_log hx hxC
  have hc := Real.log_nonneg hC
  apply abs_le.mpr
  constructor <;> linarith [neg_abs_le (Real.log y),le_abs_self (Real.log y)]

theorem integrableOn_radial_log_distance (t a b : ℝ) (hab : a≤b) :
    IntegrableOn (fun s : ℝ => |Real.log (|t-s|)|) (Icc a b) volume := by
  have hi : IntervalIntegrable (fun s : ℝ => Real.log (t-s)) volume a b := by
    simpa only [sub_sub_cancel] using
      (intervalIntegral.intervalIntegrable_log' (a := t-a) (b := t-b)).comp_sub_left t
  have hj := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hi.abs
  simpa only [Real.log_abs] using hj

theorem integrableOn_cylinder_log_distance (t a b : ℝ) (hab : a≤b)
    (θ : AddCircle (2*Real.pi)) :
    IntegrableOn (fun p : ℝ×AddCircle (2*Real.pi) => |Real.log (dist (t,θ) p)|)
      ((Icc a b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi))))
      ((volume : Measure ℝ).prod volume) := by
  let C := 1+|t|+|a|+|b|+Real.pi
  have hC : 1≤C := by dsimp [C]; linarith [abs_nonneg t,abs_nonneg a,abs_nonneg b,Real.pi_pos]
  have hi := (integrableOn_radial_log_distance t a b hab).comp_fst
    (volume : Measure (AddCircle (2*Real.pi)))
  rw [Measure.restrict_prod_eq_prod_univ] at hi
  have hc : IntegrableOn (fun _ : ℝ×AddCircle (2*Real.pi) => Real.log C)
      ((Icc a b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi)))) ((volume : Measure ℝ).prod volume) := by
    exact integrableOn_const (by
      rw [Measure.prod_prod,Real.volume_Icc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
  have hm : AEStronglyMeasurable (fun p : ℝ×AddCircle (2*Real.pi) => |Real.log (dist (t,θ) p)|)
      (((volume : Measure ℝ).prod volume).restrict ((Icc a b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi))))) := by
    exact ((continuous_const.dist continuous_id).measurable.log.norm).aestronglyMeasurable
  apply (hi.add hc).mono' hm
  filter_upwards [ae_restrict_of_ae (ae_cylinder_radial_ne_length t),
    ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with p hp hmem
  rw [Real.norm_eq_abs,abs_abs]
  apply abs_log_le_radial_majorant (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hp))) _ hC
    (cylinder_strip_distance_upper t a b θ p.2 hmem.1)
  rw [Prod.dist_eq,Real.dist_eq]
  exact le_max_left _ _

end Steklov.Realization.Analytic
