module

public import SteklovLean.Realization.Analytic.PeriodizedSeedCutNormal

@[expose] public section

/-! Exact full radial trace identity at interior cut points. The correction
trace is a proved derivative of the constructed scalar, not extra data. -/
noncomputable section
open scoped NNReal ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set

def filledPhysicalRadialCurve (k : ℝ) (base : ℝ×ℝ) (θ : AddCircle (2*Real.pi)) (r : ℝ) : ℝ×ℝ :=
  filledDoublingCentreCover k base (Complex.equivRealProdCLM (holePolarPoint r 1 θ))

theorem contDiff_filledPhysicalRadialCurve (k : ℝ) (base : ℝ×ℝ) (θ : AddCircle (2*Real.pi)) :
    ContDiff ℝ 2 (filledPhysicalRadialCurve k base θ) := by
  change ContDiff ℝ 2 (fun r : ℝ ↦
    (base.1+(r*1*circleCosine (2*Real.pi) 1 θ)/k,
      base.2+(r*1*circleSine (2*Real.pi) 1 θ)/k))
  fun_prop

def filledNativeCorrectionRadialTrace {d δ : ℝ} {α : ℝ≥0}
    (hd : d≤1/2) (hα1 : (α : ℝ)≤1) (hδ : 0≤δ) (hδ1 : δ≤1)
    (t0 : Ici (filledDoublingA d)) (θ0 : ℝ) (C : ℝ)
    (U : FilledC2HolderJet (filledDoublingA d) α) (θ : AddCircle (2*Real.pi)) (r : ℝ) : ℝ :=
  filledNativeOmegaCorrection hd hα1 hδ hδ1 C U
    (filledPhysicalRadialCurve (filledDoublingScale d t0.val) (t0.val,θ0) θ r)

theorem differentiableAt_filledNativeCorrectionRadialTrace {d δ R : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hα1 : (α : ℝ)≤1) (hδ : 0≤δ) (hδ1 : δ≤1)
    (t0 : Ici (filledDoublingA d)) (θ0 : ℝ) (C : ℝ)
    (U : FilledC2HolderJet (filledDoublingA d) α) (θ : AddCircle (2*Real.pi))
    (hinterior : filledDoublingA d<
      (filledPhysicalRadialCurve (filledDoublingScale d t0.val) (t0.val,θ0) θ R).1) :
    DifferentiableAt ℝ (filledNativeCorrectionRadialTrace hd hα1 hδ hδ1 t0 θ0 C U θ) R := by
  exact ((contDiffAt_filledNativeOmegaCorrection hd0 hd hα1 hδ hδ1 C U _ hinterior).differentiableAt
    (by norm_num)).comp R ((contDiff_filledPhysicalRadialCurve _ _ θ).differentiable (by norm_num)).differentiableAt

theorem filledPhysicalPeriodizedSeed_radial_hasDerivWithinAt {d R : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (t0 : Ici (filledDoublingA d)) (θ0 : ℝ)
    (hR : 0<R) (hR1 : R≤1) (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) (θ : AddCircle (2*Real.pi)) :
    HasDerivWithinAt (fun r ↦ filledPhysicalPeriodizedSeed t0 θ0 R f
      (filledPhysicalRadialCurve (filledDoublingScale d t0.val) (t0.val,θ0) θ r))
      (-values (poissonNormalHolderCLM hα hα1 f).val.1 θ/R) (Ici R) R := by
  have he : (fun r ↦ filledPhysicalPeriodizedSeed t0 θ0 R f
      (filledPhysicalRadialCurve (filledDoublingScale d t0.val) (t0.val,θ0) θ r))=
      (fun r ↦ verticalPeriodization (2*Real.pi*filledDoublingScale d t0.val)
        (holeCartesianFixedCutoffComplexValue R f) (holePolarPoint r 1 θ)) := by
    funext r
    exact physicalCentrePeriodization_cover_complex (filledDoublingScale_pos hd0 hd t0.property) _ _ _
  rw [he]
  exact verticalPeriodizedSeed_cut_hasDerivWithinAt
    (filledDoubling_physical_angular_period_gt_three hd0 hd t0) hR hR1 hα hα1 f θ

theorem scaledNormal_sub_identity {u v : ℝ→ℝ} {R N : ℝ} (hR : 0<R)
    (hu : HasDerivWithinAt u (-N/R) (Ici R) R) (hv : DifferentiableAt ℝ v R) :
    -R*derivWithin (fun r ↦ u r-v r) (Ici R) R=N+R*deriv v R := by
  have hd := (hu.sub hv.hasDerivAt.hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_Ici R)
  change derivWithin (fun r ↦ u r-v r) (Ici R) R= -N/R-deriv v R at hd
  rw [hd]
  field_simp
  ring

theorem filledPeriodizedHomogeneousSeed_cut_normal_identity {d δ R : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (t0 : Ici (filledDoublingA d)) (θ0 : ℝ) (hR : 0<R) (hR1 : R≤1)
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α) (θ : AddCircle (2*Real.pi))
    (hinterior : filledDoublingA d<
      (filledPhysicalRadialCurve (filledDoublingScale d t0.val) (t0.val,θ0) θ R).1) :
    -R*derivWithin (fun r ↦ filledPeriodizedHomogeneousSeed hd hα1.le hδ hδ1 t0 θ0 R f C U
      (filledPhysicalRadialCurve (filledDoublingScale d t0.val) (t0.val,θ0) θ r)) (Ici R) R=
      values (poissonNormalHolderCLM hα hα1 f).val.1 θ+
        R*deriv (filledNativeCorrectionRadialTrace hd hα1.le hδ hδ1 t0 θ0 C U θ) R := by
  have hu := filledPhysicalPeriodizedSeed_radial_hasDerivWithinAt hd0 hd t0 θ0 hR hR1 hα hα1 f θ
  have hv := differentiableAt_filledNativeCorrectionRadialTrace hd0 hd hα1.le hδ hδ1
    t0 θ0 C U θ hinterior
  exact scaledNormal_sub_identity hR hu hv

theorem filledPhysicalRadialCurve_hasDerivAt (k : ℝ) (base : ℝ×ℝ)
    (θ : AddCircle (2*Real.pi)) (r : ℝ) :
    HasDerivAt (filledPhysicalRadialCurve k base θ)
      (circleCosine (2*Real.pi) 1 θ/k,circleSine (2*Real.pi) 1 θ/k) r := by
  have hx := (((hasDerivAt_id r).mul_const (circleCosine (2*Real.pi) 1 θ)).div_const k).const_add base.1
  have hy := (((hasDerivAt_id r).mul_const (circleSine (2*Real.pi) 1 θ)).div_const k).const_add base.2
  change HasDerivAt (fun r : ℝ ↦
    (base.1+(r*1*circleCosine (2*Real.pi) 1 θ)/k,
      base.2+(r*1*circleSine (2*Real.pi) 1 θ)/k)) _ r
  simpa only [mul_one,one_mul,id_eq] using hx.prodMk hy


end Steklov.Realization.Analytic
