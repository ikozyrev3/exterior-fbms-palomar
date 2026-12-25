module

public import SteklovLean.Realization.Analytic.Holder.CircleDifferenceLift
public import SteklovLean.Realization.Analytic.Holder.SourceExtension
public import SteklovLean.Realization.Analytic.PhysicalCentrePeriodization
public import SteklovLean.Realization.Analytic.VerticalPeriodizationHolder

@[expose] public section

/-! Holder descent using shortest representatives for the genuine circle metric. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder

theorem physical_affine_complex_dist_le {k : ℝ} (hk : 0≤k) (base : ℝ×ℝ)
    (t s a b : ℝ) :
    dist (⟨k*(t-base.1),k*(a-base.2)⟩ : ℂ) ⟨k*(s-base.1),k*(b-base.2)⟩
      ≤ k*(|t-s|+|a-b|) := by
  rw [dist_eq_norm]
  have h := Complex.norm_le_abs_re_add_abs_im
    ((⟨k*(t-base.1),k*(a-base.2)⟩ : ℂ)-⟨k*(s-base.1),k*(b-base.2)⟩)
  have hr : k*(t-base.1)-k*(s-base.1)=k*(t-s) := by ring
  have hi : k*(a-base.2)-k*(b-base.2)=k*(a-b) := by ring
  simpa only [Complex.sub_re,Complex.sub_im,hr,hi,
    abs_mul,abs_of_nonneg hk,mul_add] using h

theorem physicalCentreQuotientPeriodization_holder {k : ℝ} (hk : 0<k)
    (hperiod : 3≤2*Real.pi*k) (base : ℝ×ℝ) {α : ℝ≥0}
    (q : Source ℂ α) (hq : ∀ z, 4≤‖z‖ → values q z=0)
    (p r : ℝ×AddCircle (2*Real.pi)) :
    |physicalCentreQuotientPeriodization k base (values q) p-
      physicalCentreQuotientPeriodization k base (values q) r|≤
      ((2*k)^(α : ℝ)*max (4*‖quotient q‖) (8*‖values q‖))*dist p r^(α : ℝ) := by
  obtain ⟨a,ha⟩ := QuotientAddGroup.mk_surjective p.2
  obtain ⟨h,hh,hd⟩ := exists_circle_difference_lift p.2 r.2
  have hb : ((a-h : ℝ) : AddCircle (2*Real.pi))=r.2 := by
    rw [AddCircle.coe_sub,ha]; exact hh
  let z : ℂ := ⟨k*(p.1-base.1),k*(a-base.2)⟩
  let w : ℂ := ⟨k*(r.1-base.1),k*(a-h-base.2)⟩
  have hvp : physicalCentreQuotientPeriodization k base (values q) p=
      verticalPeriodization (2*Real.pi*k) (values q) z := by
    conv_lhs => rw [← (Prod.mk.eta : (p.1,p.2)=p), ← ha]
    rfl
  have hvr : physicalCentreQuotientPeriodization k base (values q) r=
      verticalPeriodization (2*Real.pi*k) (values q) w := by
    conv_lhs => rw [← (Prod.mk.eta : (r.1,r.2)=r), ← hb]
    rfl
  have hdist : dist z w≤(2*k)*dist p r := by
    have h0 := physical_affine_complex_dist_le hk.le base p.1 r.1 a (a-h)
    have h1 : |p.1-r.1|≤dist p r := by rw [Prod.dist_eq]; exact le_max_left _ _
    have h2 : |a-(a-h)|≤dist p r := by
      rw [sub_sub_cancel,hd,Prod.dist_eq]; exact le_max_right _ _
    change dist z w≤k*(|p.1-r.1|+|a-(a-h)|) at h0
    nlinarith
  rw [hvp,hvr]
  have he := verticalPeriodization_holder hperiod q hq z w
  have hp := Real.rpow_le_rpow dist_nonneg hdist α.property
  rw [Real.mul_rpow (by positivity : 0≤2*k) dist_nonneg] at hp
  have hC : 0≤max (4*‖quotient q‖) (8*‖values q‖) := le_max_of_le_left (by positivity)
  exact he.trans ((mul_le_mul_of_nonneg_left hp hC).trans_eq (by ac_rfl))

theorem abs_physicalCentreQuotientPeriodization_le {k : ℝ}
    (hperiod : 3≤2*Real.pi*k) (base : ℝ×ℝ) {α : ℝ≥0}
    (q : Source ℂ α) (hq : ∀ z, 4≤‖z‖ → values q z=0)
    (p : ℝ×AddCircle (2*Real.pi)) :
    |physicalCentreQuotientPeriodization k base (values q) p|≤4*‖values q‖ := by
  obtain ⟨a,ha⟩ := QuotientAddGroup.mk_surjective p.2
  conv_lhs => rw [← (Prod.mk.eta : (p.1,p.2)=p), ← ha]
  exact abs_verticalPeriodization_le hperiod _ hq (fun y ↦ (values q).norm_coe_le_norm y) _

def physicalQuotientPeriodizedSource {k : ℝ} (hk : 0<k)
    (hperiod : 3≤2*Real.pi*k) (base : ℝ×ℝ) {α : ℝ≥0}
    (q : Source ℂ α) (hq : ∀ z, 4≤‖z‖ → values q z=0) :
    Source (ℝ×AddCircle (2*Real.pi)) α :=
  ofBounded (BoundedContinuousFunction.ofNormedAddCommGroup
    (physicalCentreQuotientPeriodization k base (values q))
    (continuous_physicalCentreQuotientPeriodization hk base _ (values q).continuous hq)
    (4*‖values q‖) (fun p ↦ by
      simpa only [Real.norm_eq_abs] using abs_physicalCentreQuotientPeriodization_le hperiod base q hq p))
    ((2*k)^(α : ℝ)*max (4*‖quotient q‖) (8*‖values q‖))
    (physicalCentreQuotientPeriodization_holder hk hperiod base q hq)

@[simp] theorem values_physicalQuotientPeriodizedSource {k : ℝ} (hk : 0<k)
    (hperiod : 3≤2*Real.pi*k) (base : ℝ×ℝ) {α : ℝ≥0}
    (q : Source ℂ α) (hq : ∀ z, 4≤‖z‖ → values q z=0)
    (p : ℝ×AddCircle (2*Real.pi)) :
    values (physicalQuotientPeriodizedSource hk hperiod base q hq) p=
      physicalCentreQuotientPeriodization k base (values q) p := rfl

theorem norm_values_physicalQuotientPeriodizedSource_le {k : ℝ} (hk : 0<k)
    (hperiod : 3≤2*Real.pi*k) (base : ℝ×ℝ) {α : ℝ≥0}
    (q : Source ℂ α) (hq : ∀ z, 4≤‖z‖ → values q z=0) :
    ‖values (physicalQuotientPeriodizedSource hk hperiod base q hq)‖≤4*‖values q‖ := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro p
  simpa only [Real.norm_eq_abs,values_physicalQuotientPeriodizedSource] using
    abs_physicalCentreQuotientPeriodization_le hperiod base q hq p

theorem norm_quotient_physicalQuotientPeriodizedSource_le {k : ℝ} (hk : 0<k)
    (hperiod : 3≤2*Real.pi*k) (base : ℝ×ℝ) {α : ℝ≥0}
    (q : Source ℂ α) (hq : ∀ z, 4≤‖z‖ → values q z=0) :
    ‖quotient (physicalQuotientPeriodizedSource hk hperiod base q hq)‖≤
      (2*k)^(α : ℝ)*max (4*‖quotient q‖) (8*‖values q‖) := by
  apply norm_quotient_le_of_holder_bound _ (mul_nonneg (by positivity)
    (le_max_of_le_left (by positivity)))
  intro p r
  simpa only [values_physicalQuotientPeriodizedSource] using
    physicalCentreQuotientPeriodization_holder hk hperiod base q hq p r

theorem scaledNorm_physicalQuotientPeriodizedSource_le {k R T : ℝ} (hk : 0<k)
    (hperiod : 3≤2*Real.pi*k) (base : ℝ×ℝ) (hR0 : 0≤R) (hR1 : R≤1)
    (hT : 0≤T) (hTR : T*(2*k)≤R) {α : ℝ≥0}
    (q : Source ℂ α) (hq : ∀ z, 4≤‖z‖ → values q z=0) :
    sourceScaledHolderNorm T (physicalQuotientPeriodizedSource hk hperiod base q hq)
      ≤12*sourceScaledHolderNorm R q := by
  rw [sourceScaledHolderNorm_eq,sourceScaledHolderNorm_eq]
  have hm0 : 0≤max (4*‖quotient q‖) (8*‖values q‖) := le_max_of_le_left (by positivity)
  have hp : T^(α : ℝ)*(2*k)^(α : ℝ)≤R^(α : ℝ) := by
    rw [← Real.mul_rpow hT (by positivity : 0≤2*k)]
    exact Real.rpow_le_rpow (by positivity) hTR α.property
  have hQ := norm_quotient_physicalQuotientPeriodizedSource_le hk hperiod base q hq
  have hV := norm_values_physicalQuotientPeriodizedSource_le hk hperiod base q hq
  have hprod := mul_le_mul_of_nonneg_left hQ (Real.rpow_nonneg hT (α : ℝ))
  have hprod2 := mul_le_mul_of_nonneg_right hp hm0
  have hm : max (4*‖quotient q‖) (8*‖values q‖)≤4*‖quotient q‖+8*‖values q‖ :=
    max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))
  have hprod3 := mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg hR0 (α : ℝ))
  have ht1 := Real.rpow_le_one hR0 hR1 α.property
  have hsmall := mul_le_mul_of_nonneg_right ht1 (norm_nonneg (values q))
  have hbound : T^(α : ℝ)*‖quotient (physicalQuotientPeriodizedSource hk hperiod base q hq)‖
      ≤ R^(α : ℝ)*(4*‖quotient q‖+8*‖values q‖) := by
    apply hprod.trans
    rw [← mul_assoc]
    exact hprod2.trans hprod3
  have hpos := mul_nonneg (Real.rpow_nonneg hR0 (α : ℝ)) (norm_nonneg (quotient q))
  have halg (V Q V' Q' u v : ℝ) (hv : V'≤4*V)
      (hb : u*Q'≤v*(4*Q+8*V)) (hs : v*V≤1*V) (hp : 0≤v*Q) :
      V'+u*Q'≤12*(V+v*Q) := by nlinarith only [hv,hb,hs,hp]
  exact halg _ _ _ _ _ _ hV hbound hsmall hpos

end Steklov.Realization.Analytic
