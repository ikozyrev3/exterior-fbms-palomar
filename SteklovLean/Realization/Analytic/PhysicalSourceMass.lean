module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import SteklovLean.Realization.Analytic.Holder.Source

@[expose] public section

/-! Genuine Euclidean area integrability and L1 mass estimates for physical
Holder sources. The measure is explicitly complex Lebesgue volume. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set MeasureTheory

theorem complex_closedBall_area {a : ℝ} (ha : 0≤a) :
    volume.real (Metric.closedBall (0:ℂ) a)=Real.pi*a^2 := by
  simp [Measure.real,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal ha,NNReal.coe_real_pi,mul_comm]

theorem physical_source_abs_integrableOn {α : ℝ≥0} (q : Source ℂ α)
    {a : ℝ} {D : Set ℂ} (hD : D⊆Metric.closedBall (0:ℂ) a) :
    IntegrableOn (fun z : ℂ => |values q z|) D volume :=
  ((values q).continuous.abs.continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) a)).mono_set hD

theorem physical_source_mass_le {α : ℝ≥0} (q : Source ℂ α)
    {a C : ℝ} (ha : 0≤a) (hC : 0≤C) {D : Set ℂ} (hD : D⊆Metric.closedBall (0:ℂ) a)
    (hq : ∀ z∈D, |values q z|≤C) :
    (∫ z in D, |values q z| ∂volume)≤C*(Real.pi*a^2) := by
  have hfinite : volume D<⊤ := lt_of_le_of_lt (measure_mono hD) (isCompact_closedBall (0:ℂ) a).measure_lt_top
  have hb := norm_setIntegral_le_of_norm_le_const (f := fun z : ℂ => |values q z|) (C := C) hfinite (fun z hz => by
    simpa only [Real.norm_eq_abs,abs_abs] using hq z hz)
  have hn : 0≤∫ z in D, |values q z| ∂volume := integral_nonneg (fun _ => abs_nonneg _)
  rw [Real.norm_eq_abs,abs_of_nonneg hn] at hb
  have hm := measureReal_mono (μ := volume) hD (isCompact_closedBall (0:ℂ) a).measure_ne_top
  exact hb.trans ((mul_le_mul_of_nonneg_left hm hC).trans_eq (by rw [complex_closedBall_area ha]))

end Steklov.Realization.Analytic
