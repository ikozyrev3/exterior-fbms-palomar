module

public import SteklovLean.Realization.Analytic.PhysicalCentreMeasureTransport

@[expose] public section

/-! Forward coordinate rectangles remain in the actual physical observation
patch; the physical centre scale is retained explicitly. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Set

theorem physicalCentre_forward_rectangle_norm_le {k h : ℝ} (hk : 0<k) (hh : 0≤h)
    (base p : ℝ×ℝ) (hp : ‖physicalCentreMeasureCoordinates k base p‖≤1)
    (hsmall : 4*k*h≤1) {s y : ℝ} (hs : s∈Icc p.1 (p.1+2*h))
    (hy : y∈Icc p.2 (p.2+2*h)) :
    ‖physicalCentreMeasureCoordinates k base (s,y)‖≤2 := by
  have he : physicalCentreMeasureCoordinates k base (s,y)=
      physicalCentreMeasureCoordinates k base p+(⟨k*(s-p.1),k*(y-p.2)⟩ : ℂ) := by
    apply Complex.ext
    · change k*(s-base.1)=k*(p.1-base.1)+k*(s-p.1)
      ring
    · change k*(y-base.2)=k*(p.2-base.2)+k*(y-p.2)
      ring
  have hs0 : 0≤k*(s-p.1) := mul_nonneg hk.le (sub_nonneg.mpr hs.1)
  have hy0 : 0≤k*(y-p.2) := mul_nonneg hk.le (sub_nonneg.mpr hy.1)
  have hd : ‖(⟨k*(s-p.1),k*(y-p.2)⟩ : ℂ)‖≤4*k*h := by
    have hn := Complex.norm_le_abs_re_add_abs_im (⟨k*(s-p.1),k*(y-p.2)⟩ : ℂ)
    change ‖(⟨k*(s-p.1),k*(y-p.2)⟩ : ℂ)‖≤|k*(s-p.1)|+|k*(y-p.2)| at hn
    rw [abs_of_nonneg hs0,abs_of_nonneg hy0] at hn
    have h1 := mul_le_mul_of_nonneg_left (show s-p.1≤2*h by linarith [hs.2]) hk.le
    have h2 := mul_le_mul_of_nonneg_left (show y-p.2≤2*h by linarith [hy.2]) hk.le
    nlinarith
  rw [he]
  exact (norm_add_le _ _).trans (by linarith)

end Steklov.Realization.Analytic
