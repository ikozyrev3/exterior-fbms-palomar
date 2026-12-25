module

public import SteklovLean.Realization.Analytic.PeriodizedSeedSeparation

@[expose] public section

/-! Pointwise periodization bounds need control only on the exterior
visited by the actual observation orbit, not inside the source hole. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Set Holder

theorem physicalCentre_shift_norm_ge_quotient_dist {k : ℝ} (hk : 0≤k)
    (base p : ℝ×ℝ) (n : ℤ) :
    k*dist (p.1,(p.2 : AddCircle (2*Real.pi))) (base.1,(base.2 : AddCircle (2*Real.pi)))≤
      ‖(⟨k*(p.1-base.1),k*(p.2-base.2)⟩ : ℂ)+
        (((n : ℝ)*(2*Real.pi*k) : ℝ) : ℂ)*Complex.I‖ := by
  let c := (n : ℝ)*(2*Real.pi)
  have hc : (c : AddCircle (2*Real.pi))=0 := by
    change (((n : ℝ)*(2*Real.pi) : ℝ) : AddCircle (2*Real.pi))=0
    rw [← zsmul_eq_mul,AddCircle.coe_zsmul,AddCircle.coe_period,zsmul_zero]
  have h := physicalCentre_quotient_dist_le_norm hk base (p.1,p.2+c)
  have he : (⟨k*(p.1-base.1),k*(p.2-base.2)⟩ : ℂ)+
      (((n : ℝ)*(2*Real.pi*k) : ℝ) : ℂ)*Complex.I=
      (⟨k*(p.1-base.1),k*(p.2+c-base.2)⟩ : ℂ) := by
    apply Complex.ext <;> simp [c] <;> ring
  rw [he]
  simpa only [AddCircle.coe_add,hc,add_zero] using h


end Steklov.Realization.Analytic
