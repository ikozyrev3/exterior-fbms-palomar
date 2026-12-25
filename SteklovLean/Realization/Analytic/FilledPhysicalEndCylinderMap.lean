module

public import SteklovLean.Realization.Analytic.FilledPhysicalPeriodizedForcing
public import SteklovLean.Realization.Analytic.VerticalPeriodizationSeparation

@[expose] public section

/-! The actual affine physical coordinate cover maps to the global filled
angular cylinder. Periodized values pull back to the literal vertical sum. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_15739a03_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def filledDoublingPhysicalEndCylinderMap (d k : ℝ) (base : ℝ × ℝ)
    (z : filledDoublingComplexEndDomain d k base) : FilledCylinder (filledDoublingA d) :=
  let p := filledDoublingCentreCover k base (Complex.equivRealProdCLM z.val)
  (⟨p.1,z.property⟩,(p.2 : AddCircle (2*Real.pi)))

theorem continuous_filledDoublingPhysicalEndCylinderMap (d k : ℝ) (base : ℝ × ℝ) :
    Continuous (filledDoublingPhysicalEndCylinderMap d k base) := by
  have hc : Continuous (fun z : filledDoublingComplexEndDomain d k base => Complex.equivRealProdCLM z.val) :=
    Complex.equivRealProdCLM.continuous.comp continuous_subtype_val
  have hx : Continuous (fun z : filledDoublingComplexEndDomain d k base =>
      base.1+(Complex.equivRealProdCLM z.val).1/k) := continuous_const.add (hc.fst.div_const k)
  have hy : Continuous (fun z : filledDoublingComplexEndDomain d k base =>
      base.2+(Complex.equivRealProdCLM z.val).2/k) := continuous_const.add (hc.snd.div_const k)
  have ht : Continuous (fun z : filledDoublingComplexEndDomain d k base =>
      (⟨(filledDoublingCentreCover k base (Complex.equivRealProdCLM z.val)).1,z.property⟩ : Ici (filledDoublingA d))) :=
    hx.subtype_mk _
  have hθ : Continuous (fun z : filledDoublingComplexEndDomain d k base =>
      ((filledDoublingCentreCover k base (Complex.equivRealProdCLM z.val)).2 : AddCircle (2*Real.pi))) :=
    continuous_quotient_mk'.comp hy
  exact ht.prodMk hθ

theorem physicalCentreQuotientPeriodization_cover {d k : ℝ} (hk : 0<k)
    (base : ℝ × ℝ) (f : ℂ → ℝ) (z : filledDoublingComplexEndDomain d k base) :
    physicalCentreQuotientPeriodization k base f
      ((filledDoublingPhysicalEndCylinderMap d k base z).1.val,(filledDoublingPhysicalEndCylinderMap d k base z).2)=
        verticalPeriodization (2*Real.pi*k) f z.val := by
  change physicalCentrePeriodization k base f (filledDoublingCentreCover k base (Complex.equivRealProdCLM z.val))=_
  unfold physicalCentrePeriodization
  have hc := filledDoublingCentreCoordinates_cover hk base (Complex.equivRealProdCLM z.val)
  have he : (⟨k*((filledDoublingCentreCover k base (Complex.equivRealProdCLM z.val)).1-base.1),
      k*((filledDoublingCentreCover k base (Complex.equivRealProdCLM z.val)).2-base.2)⟩ : ℂ)=z.val :=
    Complex.equivRealProdCLM.injective hc
  rw [he]

theorem filledPhysicalPeriodizedForcing_pullback {d : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (t0 : Ici (filledDoublingA d)) (θ0 : ℝ) (q : Source ℂ α)
    (z : filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val,θ0)) :
    filledPhysicalPeriodizedForcing t0 θ0 q
      (filledDoublingPhysicalEndCylinderMap d (filledDoublingScale d t0.val) (t0.val,θ0) z)=
        verticalPeriodization (2*Real.pi*filledDoublingScale d t0.val) (values q) z.val :=
  physicalCentreQuotientPeriodization_cover (filledDoublingScale_pos hd0 hd t0.property) (t0.val,θ0) (values q) z

theorem filledPhysicalPeriodizedForcing_pullback_inner {d : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (t0 : Ici (filledDoublingA d)) (θ0 : ℝ) (q : Source ℂ α)
    (hq : ∀ z∈filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val,θ0),
      2≤‖z‖ → values q z=0)
    (z : filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val,θ0)) (hz : ‖z.val‖≤1) :
    filledPhysicalPeriodizedForcing t0 θ0 q
      (filledDoublingPhysicalEndCylinderMap d (filledDoublingScale d t0.val) (t0.val,θ0) z)=values q z.val := by
  rw [filledPhysicalPeriodizedForcing_pullback hd0 hd]
  apply verticalPeriodization_eq_on_inner_domain (filledDoubling_physical_angular_period_ge_three hd0 hd t0)
    (values q) _ hq z.property hz
  intro w hw n
  exact (mem_filledDoublingComplexEndDomain_vertical_shift
    (filledDoublingScale_pos hd0 hd t0.property) (t0.val,θ0) w ((n : ℝ)*(2*Real.pi*filledDoublingScale d t0.val))).mpr hw

end Steklov.Realization.Analytic
