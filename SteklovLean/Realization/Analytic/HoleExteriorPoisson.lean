module

public import SteklovLean.Realization.Analytic.Holder.CirclePoissonMeanZeroDecay
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonRadius

@[expose] public section

/-! Actual exterior Poisson slices at physical radii, including the cut trace. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder MeasureTheory Set
local instance localInstance_ef7f48bb_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem norm_circlePoissonSource_meanZero_le {ρ : ℝ} (hρ0 : 0≤ρ) (hρ1 : ρ<1)
    {α : ℝ≥0} (f : Source (AddCircle (2*Real.pi)) α)
    (hf : (∫ θ, values f θ ∂AddCircle.haarAddCircle)=0) :
    ‖circlePoissonSourceCLM hρ0 hρ1 α f‖≤12*ρ*‖f‖ := by
  by_cases hsmall : ρ≤(1 : ℝ)/2
  · exact norm_circlePoissonSource_meanZero_small_le hρ0 hsmall f hf
  · have hc : ‖circlePoissonSourceCLM hρ0 hρ1 α f‖≤‖f‖ :=
      norm_circlePoissonSource_apply_le hρ0 hρ1 α f
    exact hc.trans (le_mul_of_one_le_left (norm_nonneg f) (by linarith : 1≤12*ρ))

def holeExteriorPoissonSource {R r : ℝ} (hR : 0<R) (hr : R≤r)
    {α : ℝ≥0} (f : Source (AddCircle (2*Real.pi)) α) : Source (AddCircle (2*Real.pi)) α :=
  if h : r=R then f else
    circlePoissonSourceCLM (div_nonneg hR.le (hR.trans_le hr).le)
      ((div_lt_one (hR.trans_le hr)).mpr (lt_of_le_of_ne hr (Ne.symm h))) α f

theorem holeExteriorPoissonSource_boundary {R : ℝ} (hR : 0<R) {α : ℝ≥0}
    (f : Source (AddCircle (2*Real.pi)) α) :
    holeExteriorPoissonSource hR le_rfl f=f := by
  simp [holeExteriorPoissonSource]

theorem holeExteriorPoissonSource_interior {R r : ℝ} (hR : 0<R) (hr : R<r)
    {α : ℝ≥0} (f : Source (AddCircle (2*Real.pi)) α) :
    holeExteriorPoissonSource hR hr.le f=
      circlePoissonSourceCLM (div_nonneg hR.le (hR.trans hr).le)
        ((div_lt_one (hR.trans hr)).mpr hr) α f := by
  unfold holeExteriorPoissonSource
  simp only [dif_neg hr.ne']

theorem norm_holeExteriorPoissonSource_le {R r : ℝ} (hR : 0<R) (hr : R≤r)
    {α : ℝ≥0} (f : Source (AddCircle (2*Real.pi)) α)
    (hf : (∫ θ, values f θ ∂AddCircle.haarAddCircle)=0) :
    ‖holeExteriorPoissonSource hR hr f‖≤(12*R/r)*‖f‖ := by
  by_cases he : r=R
  · subst r
    rw [holeExteriorPoissonSource_boundary]
    have hdiv : 12*R/R=12 := mul_div_cancel_right₀ 12 hR.ne'
    rw [hdiv]
    nlinarith only [norm_nonneg f]
  · have hlt : R<r := lt_of_le_of_ne hr (Ne.symm he)
    rw [holeExteriorPoissonSource_interior hR hlt]
    exact (norm_circlePoissonSource_meanZero_le
      (div_nonneg hR.le (hR.trans hlt).le) ((div_lt_one (hR.trans hlt)).mpr hlt) f hf).trans_eq (by ring)

theorem abs_holeExteriorPoissonSource_le {R r : ℝ} (hR : 0<R) (hr : R≤r)
    {α : ℝ≥0} (f : Source (AddCircle (2*Real.pi)) α)
    (hf : (∫ θ, values f θ ∂AddCircle.haarAddCircle)=0) (θ : AddCircle (2*Real.pi)) :
    |values (holeExteriorPoissonSource hR hr f) θ|≤(12*R/r)*‖f‖ :=
  (abs_values_le_norm _ θ).trans (norm_holeExteriorPoissonSource_le hR hr f hf)

def holeExteriorPoissonRadiusMap {R : ℝ} (hR : 0<R) : C(Ici R,Icc (0 : ℝ) 1) :=
  ⟨fun r => ⟨R/r.val,⟨div_nonneg hR.le (hR.trans_le r.property).le,
    (div_le_one (hR.trans_le r.property)).mpr r.property⟩⟩,
    (continuous_const.div continuous_subtype_val (fun r => (hR.trans_le r.property).ne')).subtype_mk _⟩

def holeExteriorPoissonContinuous {R : ℝ} (hR : 0<R)
    (f : C(AddCircle (2*Real.pi),ℝ)) : C(Ici R,C(AddCircle (2*Real.pi),ℝ)) :=
  (circlePoissonClosedRadius f).comp (holeExteriorPoissonRadiusMap hR)

theorem holeExteriorPoissonContinuous_source_values {R : ℝ} (hR : 0<R)
    {α : ℝ≥0} (f : Source (AddCircle (2*Real.pi)) α) (r : Ici R)
    (θ : AddCircle (2*Real.pi)) :
    holeExteriorPoissonContinuous hR ⟨values f,(values f).continuous⟩ r θ=
      values (holeExteriorPoissonSource hR r.property f) θ := by
  by_cases he : r.val=R
  · have hr : r=(⟨R,show R≤R from le_rfl⟩ : Ici R) := Subtype.ext he
    subst r
    rw [holeExteriorPoissonSource_boundary]
    change circlePoissonFamily (R/R) _ θ=_
    rw [div_self hR.ne']
    simp only [circlePoissonFamily]
    simp
  · have hlt : R<r.val := lt_of_le_of_ne r.property (Ne.symm he)
    rw [holeExteriorPoissonSource_interior hR hlt]
    change circlePoissonFamily (R/r.val) _ θ=_
    rw [circlePoissonFamily_eq (div_nonneg hR.le (hR.trans hlt).le)
      ((div_lt_one (hR.trans hlt)).mpr hlt)]
    rfl

end Steklov.Realization.Analytic
