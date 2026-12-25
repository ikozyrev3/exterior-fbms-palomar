module

public import SteklovLean.Realization.Analytic.PeriodizedSeedSeparation

@[expose] public section

/-! Receiving-cut separation and pointwise normal estimates retain both
physical centre scales. Small source-to-solution bounds remain separate. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

theorem filledPhysicalRadialCurve_quotient_dist_le {k S : ℝ} (hk : 0<k) (hS : 0≤S)
    (base : ℝ×ℝ) (θ : AddCircle (2*Real.pi)) :
    dist ((filledPhysicalRadialCurve k base θ S).1,
        ((filledPhysicalRadialCurve k base θ S).2 : AddCircle (2*Real.pi)))
      (base.1,(base.2 : AddCircle (2*Real.pi)))≤S/k := by
  rw [Prod.dist_eq]
  apply max_le
  · rw [Real.dist_eq]
    change |base.1+(S*1*circleCosine (2*Real.pi) 1 θ)/k-base.1|≤S/k
    rw [add_sub_cancel_left,abs_div,abs_mul,mul_one,abs_of_nonneg hS,abs_of_pos hk]
    exact div_le_div_of_nonneg_right
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_circleCosine_le_one _ _ θ) hS) hk.le
  · have h := circle_coe_dist_le_abs (base.2+S*circleSine (2*Real.pi) 1 θ/k) base.2
    have hb : |base.2+S*circleSine (2*Real.pi) 1 θ/k-base.2|≤S/k := by
      rw [add_sub_cancel_left,abs_div,abs_mul,abs_of_nonneg hS,abs_of_pos hk]
      exact div_le_div_of_nonneg_right
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_circleSine_le_one _ _ θ) hS) hk.le
    change dist ((base.2+(S*1*circleSine (2*Real.pi) 1 θ)/k : ℝ) : AddCircle (2*Real.pi))
      (base.2 : AddCircle (2*Real.pi))≤S/k
    simpa only [mul_one] using h.trans hb

theorem otherCut_strict_support_separation {d S : ℝ}
    (hd0 : FilledRange d) (hd : d≤1/2) (t0 t1 : Ici (filledDoublingA d)) (θ0 θ1 : ℝ)
    (hS : 0≤S) (θ : AddCircle (2*Real.pi))
    (hsep : 2+filledDoublingScale d t0.val*(S/filledDoublingScale d t1.val)<
      filledDoublingScale d t0.val*dist (t1.val,(θ1 : AddCircle (2*Real.pi)))
        (t0.val,(θ0 : AddCircle (2*Real.pi)))) :
    2<filledDoublingScale d t0.val*
      dist ((filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val,θ1) θ S).1,
        ((filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val,θ1) θ S).2 : AddCircle (2*Real.pi)))
        (t0.val,(θ0 : AddCircle (2*Real.pi))) := by
  have hrad := filledPhysicalRadialCurve_quotient_dist_le
    (filledDoublingScale_pos hd0 hd t1.property) hS (t1.val,θ1) θ
  have htri := dist_triangle (t1.val,(θ1 : AddCircle (2*Real.pi)))
    ((filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val,θ1) θ S).1,
      ((filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val,θ1) θ S).2 : AddCircle (2*Real.pi)))
    (t0.val,(θ0 : AddCircle (2*Real.pi)))
  rw [dist_comm (t1.val,(θ1 : AddCircle (2*Real.pi)))
    ((filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val,θ1) θ S).1,
      ((filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val,θ1) θ S).2 : AddCircle (2*Real.pi)))] at htri
  have hm := mul_le_mul_of_nonneg_left hrad (filledDoublingScale_pos hd0 hd t0.property).le
  have ht := mul_le_mul_of_nonneg_left htri (filledDoublingScale_pos hd0 hd t0.property).le
  simp only [mul_add] at ht
  linarith

theorem otherCut_homogeneous_conormal_identity {d δ R S : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hα1 : (α : ℝ)≤1) (hδ : 0≤δ) (hδ1 : δ≤1)
    (t0 t1 : Ici (filledDoublingA d)) (θ0 θ1 : ℝ) (f : CircleC2Jet α)
    (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α) (hS : 0≤S)
    (θ : AddCircle (2*Real.pi))
    (hsep : 2+filledDoublingScale d t0.val*(S/filledDoublingScale d t1.val)<
      filledDoublingScale d t0.val*dist (t1.val,(θ1 : AddCircle (2*Real.pi)))
        (t0.val,(θ0 : AddCircle (2*Real.pi))))
    (hinterior : filledDoublingA d<
      (filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val,θ1) θ S).1) :
    filledPhysicalCutScaledConormalTrace d (filledDoublingScale d t1.val) (t1.val,θ1) θ S
      (filledPeriodizedHomogeneousSeed hd hα1 hδ hδ1 t0 θ0 R f C U)=
      (filledDoublingScale d t1.val/
        filledDoublingScale d (filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val,θ1) θ S).1)*
      S*deriv (filledNativeCorrectionRadialTrace hd hα1 hδ hδ1 t1 θ1 C U θ) S := by
  rw [filledPeriodizedHomogeneousSeed_conormal_of_separation hd0 hd hα1 hδ hδ1 t0 θ0 f C U (t1.val,θ1) θ
    (otherCut_strict_support_separation hd0 hd t0 t1 θ0 θ1 hS θ hsep),
    filledPhysicalCutScaledConormalTrace_factor]
  have hdif := differentiableAt_filledNativeCorrectionRadialTrace hd0 hd hα1 hδ hδ1 t1 θ1 C U θ hinterior
  change -(filledDoublingScale d t1.val/
      filledDoublingScale d (filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val,θ1) θ S).1*
      (-S*derivWithin (filledNativeCorrectionRadialTrace hd hα1 hδ hδ1 t1 θ1 C U θ) (Ici S) S))=_
  rw [hdif.derivWithin (uniqueDiffWithinAt_Ici S)]
  ring


end Steklov.Realization.Analytic
