module

public import SteklovLean.Realization.Analytic.HomogeneousCutNormalIdentity

@[expose] public section

/-! At a boundary-centre half-cut endpoint the physical radial curve
is tangential to the boundary. Actual angular compatibility gives its trace. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

theorem filledNativeCorrectionRadialTrace_boundary_value {d δ : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hα1 : (α : ℝ)≤1) (hδ : 0≤δ) (hδ1 : δ≤1)
    (t0 : Ici (filledDoublingA d)) (ht0 : t0.val=filledDoublingA d) (θ0 : ℝ)
    (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α) (θ : AddCircle (2*Real.pi))
    (hcos : circleCosine (2*Real.pi) 1 θ=0) (r : ℝ) :
    filledNativeCorrectionRadialTrace hd hα1 hδ hδ1 t0 θ0 C U θ r=
      C+Real.exp (-δ*t0.val)*values (U.val 0)
        (t0,((θ0+r*circleSine (2*Real.pi) 1 θ/filledDoublingScale d t0.val : ℝ) : AddCircle (2*Real.pi))) := by
  have hcurve : filledPhysicalRadialCurve (filledDoublingScale d t0.val) (t0.val,θ0) θ r=
      (t0.val,θ0+r*circleSine (2*Real.pi) 1 θ/filledDoublingScale d t0.val) := by
    apply Prod.ext
    · change t0.val+(r*1*circleCosine (2*Real.pi) 1 θ)/filledDoublingScale d t0.val=t0.val
      rw [hcos]; simp
    · change θ0+(r*1*circleSine (2*Real.pi) 1 θ)/filledDoublingScale d t0.val=_
      rw [mul_one]
  unfold filledNativeCorrectionRadialTrace
  rw [hcurve]
  unfold filledNativeOmegaCorrection filledUnitCoordinateLift
  have hΩ : filledDoublingArticleOmega d
      (t0.val,θ0+r*circleSine (2*Real.pi) 1 θ/filledDoublingScale d t0.val)=1 := by
    rw [ht0]
    exact filledDoublingArticleOmega_boundary hd0 hd _
  rw [hΩ,one_mul]
  have hr : halfLineRetraction (filledDoublingA d) t0.val=t0 := Subtype.ext (halfLineRetraction_eq t0.property)
  simp only [zero_add,hr]
  exact filledCylinderEndC2Jet_value hα1 (filledDoublingA_nonneg hd) hδ hδ1 C U _

theorem filledNativeCorrectionRadialTrace_boundary_hasDerivAt {d δ R : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hα1 : (α : ℝ)≤1) (hδ : 0≤δ) (hδ1 : δ≤1)
    (t0 : Ici (filledDoublingA d)) (ht0 : t0.val=filledDoublingA d) (θ0 : ℝ)
    (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α) (θ : AddCircle (2*Real.pi))
    (hcos : circleCosine (2*Real.pi) 1 θ=0) :
    HasDerivAt (filledNativeCorrectionRadialTrace hd hα1 hδ hδ1 t0 θ0 C U θ)
      (Real.exp (-δ*t0.val)*(values (U.val 2)
        (t0,((θ0+R*circleSine (2*Real.pi) 1 θ/filledDoublingScale d t0.val : ℝ) : AddCircle (2*Real.pi)))*
          (circleSine (2*Real.pi) 1 θ/filledDoublingScale d t0.val))) R := by
  have ha := filledC2HolderJet_angular_derivative U 0 t0
    (θ0+R*circleSine (2*Real.pi) 1 θ/filledDoublingScale d t0.val)
  change HasDerivAt (fun x : ℝ ↦ values (U.val 0) (t0,(x : AddCircle (2*Real.pi)))) _ _ at ha
  have hy : HasDerivAt (fun r : ℝ ↦ θ0+r*circleSine (2*Real.pi) 1 θ/filledDoublingScale d t0.val)
      (circleSine (2*Real.pi) 1 θ/filledDoublingScale d t0.val) R := by
    simpa only [one_mul,id_eq] using
      (((hasDerivAt_id R).mul_const (circleSine (2*Real.pi) 1 θ)).div_const (filledDoublingScale d t0.val)).const_add θ0
  have h := ((ha.comp R hy).const_mul (Real.exp (-δ*t0.val))).const_add C
  have he : filledNativeCorrectionRadialTrace hd hα1 hδ hδ1 t0 θ0 C U θ=
      (fun r ↦ C+Real.exp (-δ*t0.val)*values (U.val 0)
        (t0,((θ0+r*circleSine (2*Real.pi) 1 θ/filledDoublingScale d t0.val : ℝ) : AddCircle (2*Real.pi)))) :=
    funext (filledNativeCorrectionRadialTrace_boundary_value hd0 hd hα1 hδ hδ1 t0 ht0 θ0 C U θ hcos)
  rw [he]
  exact h


theorem halfCut_homogeneous_normal_identity {d δ R : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (t0 : Ici (filledDoublingA d)) (ht0 : t0.val=filledDoublingA d) (θ0 : ℝ)
    (hR : 0<R) (hR1 : R≤1) (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α)
    (θ : AddCircle (2*Real.pi)) (hcos : 0≤circleCosine (2*Real.pi) 1 θ) :
    DifferentiableAt ℝ (filledNativeCorrectionRadialTrace hd hα1.le hδ hδ1 t0 θ0 C U θ) R ∧
    -R*derivWithin (fun r ↦ filledPeriodizedHomogeneousSeed hd hα1.le hδ hδ1 t0 θ0 R f C U
      (filledPhysicalRadialCurve (filledDoublingScale d t0.val) (t0.val,θ0) θ r)) (Ici R) R=
      values (poissonNormalHolderCLM hα hα1 f).val.1 θ+
        R*deriv (filledNativeCorrectionRadialTrace hd hα1.le hδ hδ1 t0 θ0 C U θ) R := by
  have hv : DifferentiableAt ℝ (filledNativeCorrectionRadialTrace hd hα1.le hδ hδ1 t0 θ0 C U θ) R := by
    by_cases hz : circleCosine (2*Real.pi) 1 θ=0
    · exact (filledNativeCorrectionRadialTrace_boundary_hasDerivAt hd0 hd hα1.le hδ hδ1 t0 ht0 θ0 C U θ hz).differentiableAt
    · have hc : 0<circleCosine (2*Real.pi) 1 θ := lt_of_le_of_ne hcos (Ne.symm hz)
      apply differentiableAt_filledNativeCorrectionRadialTrace hd0 hd hα1.le hδ hδ1 t0 θ0 C U θ
      change filledDoublingA d<t0.val+(R*1*circleCosine (2*Real.pi) 1 θ)/filledDoublingScale d t0.val
      rw [ht0]
      have hp : 0<(R*1*circleCosine (2*Real.pi) 1 θ)/filledDoublingScale d (filledDoublingA d) :=
        div_pos (by positivity) (filledDoublingScale_pos_all hd0 hd _)
      linarith
  exact ⟨hv,scaledNormal_sub_identity hR
    (filledPhysicalPeriodizedSeed_radial_hasDerivWithinAt hd0 hd t0 θ0 hR hR1 hα hα1 f θ) hv⟩

end Steklov.Realization.Analytic
