module

public import SteklovLean.Realization.Analytic.FilledNativeOmegaCorrection

@[expose] public section

/-! Exact one-sided Robin-to-Neumann conversion for the constructed
native correction at the actual geometric boundary. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter

theorem filledDoublingArticleOmega_boundary_hasDerivAt {d : ℝ}
    (hd0 : FilledRange d) (hd : d≤1/2) (θ : ℝ) :
    HasDerivAt (fun t ↦ filledDoublingArticleOmega d (t,θ))
      (-filledDoublingC d) (filledDoublingA d) := by
  have hn : ‖(filledDoublingNativeImmersion hd0 hd).toFun (filledDoublingA d,θ)‖=1 := by
    have h := filledDoublingNativeImmersion_norm_sq hd0 hd (filledDoublingA d) θ
    rw [filledDoublingRadiusSq_boundary hd0 hd] at h
    nlinarith [norm_nonneg ((filledDoublingNativeImmersion hd0 hd).toFun (filledDoublingA d,θ))]
  have he := (filledDoublingArticleOmega_eventually_collar hd0 hd (filledDoublingA d,θ)
    (by rw [hn]; norm_num)).comp_tendsto
    ((continuous_id.prodMk continuous_const).tendsto (filledDoublingA d))
  simp only [Function.comp_def,id_eq] at he
  have hv : Real.exp (-filledDoublingLogRadius d (filledDoublingA d))=1 :=
    he.eq_of_nhds.symm.trans (filledDoublingArticleOmega_boundary hd0 hd θ)
  have hD := ((filledDoublingLogRadius_hasDerivAt hd0 hd (filledDoublingA d)).neg).exp
  simp only [Pi.neg_apply] at hD
  rw [filledDoublingLogRadiusFirst_boundary hd0 hd,hv,one_mul] at hD
  exact hD.congr_of_eventuallyEq he

theorem filledNativeOmegaCorrection_boundary_hasDerivWithinAt {d δ : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hα1 : (α : ℝ)≤1) (hδ : 0≤δ) (hδ1 : δ≤1)
    (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α) (θ : ℝ) :
    HasDerivWithinAt (fun t ↦ filledNativeOmegaCorrection hd hα1 hδ hδ1 C U (t,θ))
      (filledWeightedEndRobin (filledDoublingC d) δ C U (θ : AddCircle (2*Real.pi)))
      (Ici (filledDoublingA d)) (filledDoublingA d) := by
  let E := filledCylinderEndC2Jet hα1 (filledDoublingA_nonneg hd) hδ hδ1 C U
  let a : Ici (filledDoublingA d) := ⟨filledDoublingA d,by change filledDoublingA d≤filledDoublingA d; exact le_rfl⟩
  have hr := filledC2HolderJet_radial_derivative E 0 a (θ : AddCircle (2*Real.pi))
  change HasDerivWithinAt (fun t ↦ values (E.val 0) (halfLineRetraction (filledDoublingA d) t,
      (θ : AddCircle (2*Real.pi)))) (values (E.val 1) (a,(θ : AddCircle (2*Real.pi))))
      (Ici (filledDoublingA d)) (filledDoublingA d) at hr
  have hprod := (filledDoublingArticleOmega_boundary_hasDerivAt hd0 hd θ).hasDerivWithinAt.mul hr
  have he : ((fun t ↦ filledDoublingArticleOmega d (t,θ)) *
      (fun t ↦ values (E.val 0) (halfLineRetraction (filledDoublingA d) t,(θ : AddCircle (2*Real.pi)))))=
      (fun t ↦ filledNativeOmegaCorrection hd hα1 hδ hδ1 C U (t,θ)) := by
    funext t
    simp only [Pi.mul_apply,filledNativeOmegaCorrection,filledUnitCoordinateLift,zero_add]
    rfl
  rw [he] at hprod
  apply hprod.congr_deriv
  rw [filledDoublingArticleOmega_boundary hd0 hd θ,one_mul]
  have hret : halfLineRetraction (filledDoublingA d) (filledDoublingA d)=a :=
    Subtype.ext (halfLineRetraction_eq le_rfl)
  rw [hret]
  have h := filledCylinderEndC2Jet_robin hα1 (filledDoublingA_nonneg hd) hδ hδ1 (filledDoublingC d) C U (θ : AddCircle (2*Real.pi))
  change values (E.val 1) (a,(θ : AddCircle (2*Real.pi)))-
    filledDoublingC d*values (E.val 0) (a,(θ : AddCircle (2*Real.pi)))=_ at h
  linear_combination h

theorem filledNativeOmegaCorrection_physical_neumann {d δ : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hα1 : (α : ℝ)≤1) (hδ : 0≤δ) (hδ1 : δ≤1)
    (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α) (θ : ℝ)
    (hR : filledWeightedEndRobin (filledDoublingC d) δ C U (θ : AddCircle (2*Real.pi))=0) :
    HasDerivWithinAt (fun s ↦ filledNativeOmegaCorrection hd hα1 hδ hδ1 C U
      (filledDoublingA d+s/filledDoublingC d,θ)) 0 (Ici 0) 0 := by
  have h := filledNativeOmegaCorrection_boundary_hasDerivWithinAt hd0 hd hα1 hδ hδ1 C U θ
  rw [hR] at h
  have hg : HasDerivAt (fun s : ℝ ↦ filledDoublingA d+s/filledDoublingC d)
      (1/filledDoublingC d) 0 :=
    ((hasDerivAt_id 0).div_const (filledDoublingC d)).const_add (filledDoublingA d)
  have hm : MapsTo (fun s : ℝ ↦ filledDoublingA d+s/filledDoublingC d) (Ici 0) (Ici (filledDoublingA d)) := by
    intro s hs
    exact le_add_of_nonneg_right (div_nonneg hs (filledDoublingC_pos hd).le)
  simpa only [Function.comp_def,zero_mul] using
    h.comp_of_eq 0 hg.hasDerivWithinAt hm (by simp)


end Steklov.Realization.Analytic
