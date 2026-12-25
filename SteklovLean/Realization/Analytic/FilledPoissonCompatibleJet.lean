module

public import SteklovLean.Realization.Analytic.FilledCylinderC2HolderJet
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonC2Holder
public import SteklovLean.RegularEndGraph

@[expose] public section

/-! Actual Poisson extension in the compatible closed-cylinder carrier.
Interior radial differentiation plus continuous closed Sources proves the
boundary compatibility; no derivative compatibility is an input field. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set

theorem filledRadialCompatible_of_interior_hasDerivAt {a : ℝ} {α : ℝ≥0}
    (u v : FilledCylinderSource a α)
    (hd : ∀ t (ht : a<t) θ, HasDerivAt (fun s => values u (halfLineRetraction a s,θ))
      (values v ((⟨t,ht.le⟩ : Ici a),θ)) t) :
    (u,v)∈filledRadialCompatibleSubmodule a α := by
  apply (mem_filledRadialCompatible_iff (u,v)).mpr
  intro θ x y
  have hx : halfLineRetraction a x.val=x := Subtype.ext (halfLineRetraction_eq x.property)
  have hy : halfLineRetraction a y.val=y := Subtype.ext (halfLineRetraction_eq y.property)
  have hmin : a≤min x.val y.val := le_min x.property y.property
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (continuous_filledSourceRadialExtension u θ).continuousOn
    (by
      intro s hs
      have ha : a<s := lt_of_le_of_lt hmin hs.1
      have hr : halfLineRetraction a s=(⟨s,ha.le⟩ : Ici a) := Subtype.ext (halfLineRetraction_eq ha.le)
      rw [hr]
      exact (hd s ha θ).hasDerivWithinAt)
    ((continuous_filledSourceRadialExtension v θ).intervalIntegrable x.val y.val)
  rw [hx,hy] at h
  exact h.symm

def filledPoissonCoordinates {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) : FilledC2HolderAmbient 0 α :=
  let U := poissonC2HolderCLM hα hα1 f
  ![U.1,U.2.1,U.2.2.1,U.2.2.2.1,U.2.2.2.2.1,U.2.2.2.2.2]

theorem filledPoissonCoordinates_values {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) (p : FilledCylinder 0) (i : Fin 6) :
    values (filledPoissonCoordinates hα hα1 f i) p =
      (![halfCylinderPoisson f.val.1 p,halfCylinderPoissonJetRadial f p,
        halfCylinderPoisson f.val.2.1 p,halfCylinderPoissonJetSecondRadial f p,
        halfCylinderPoissonJetMixed hα f p,
        halfCylinderPoisson (sourceToContinuousCLM α f.val.2.2) p] : Fin 6 → ℝ) i := by
  have h := poissonC2HolderCLM_values hα hα1 f p
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2

theorem filledPoissonCoordinates_compatible {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) : filledPoissonCoordinates hα hα1 f∈filledC2JetSubmodule 0 α := by
  apply (mem_filledC2JetSubmodule_iff _).mpr
  have hval := filledPoissonCoordinates_values hα hα1 f
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply filledRadialCompatible_of_interior_hasDerivAt
    intro t ht θ
    simp only [hval,Matrix.cons_val_zero,Matrix.cons_val_one]
    rw [halfCylinderPoissonJetRadial_eq f ⟨t,ht.le⟩ ht θ]
    apply (hasDerivAt_logarithmicPoissonValue f.val.1 ht θ).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hs : 0<s := hs
    have he : halfLineRetraction 0 s=⟨s,hs.le⟩ := Subtype.ext (halfLineRetraction_eq hs.le)
    rw [he]
    exact (logarithmicPoissonValue_eq_halfCylinder f.val.1 ⟨s,hs.le⟩ θ).symm
  · apply filledRadialCompatible_of_interior_hasDerivAt
    intro t ht θ
    simp only [hval,Matrix.cons_val_one,Matrix.cons_val_three]
    apply (hasDerivAt_logarithmicPoissonRadial_jet f ⟨t,ht.le⟩ ht θ).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hs : 0<s := hs
    have he : halfLineRetraction 0 s=⟨s,hs.le⟩ := Subtype.ext (halfLineRetraction_eq hs.le)
    rw [he]
    change halfCylinderPoissonJetRadial f (⟨s,hs.le⟩,θ)=logarithmicPoissonRadial f.val.1 s θ
    exact halfCylinderPoissonJetRadial_eq f ⟨s,hs.le⟩ hs θ
  · apply filledRadialCompatible_of_interior_hasDerivAt
    intro t ht θ
    simp only [hval,Matrix.cons_val_two,Matrix.cons_val_four]
    apply ((hasDerivWithinAt_logarithmicPoissonFirst_closed hα f ⟨t,ht.le⟩ θ).hasDerivAt
      (Ici_mem_nhds ht)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hs : 0<s := hs
    have he : halfLineRetraction 0 s=⟨s,hs.le⟩ := Subtype.ext (halfLineRetraction_eq hs.le)
    rw [he]
    exact (logarithmicPoissonValue_eq_halfCylinder f.val.2.1 ⟨s,hs.le⟩ θ).symm
  · apply filledAngularCompatible_of_hasDerivAt
    intro t θ
    simp only [hval,Matrix.cons_val_zero,Matrix.cons_val_two]
    exact halfCylinderPoisson_jet_first f t θ
  · apply filledAngularCompatible_of_hasDerivAt
    intro t θ
    simp only [hval,Matrix.cons_val_one,Matrix.cons_val_four]
    exact hasDerivAt_halfCylinderPoissonJetRadial_angular hα f t θ
  · apply filledAngularCompatible_of_hasDerivAt
    intro t θ
    simp only [hval,Matrix.cons_val_two,Matrix.cons_val_succ,Matrix.cons_val_zero]
    exact halfCylinderPoisson_jet_second f t θ

def filledPoissonCompatibleJet {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) : FilledC2HolderJet 0 α :=
  ⟨filledPoissonCoordinates hα hα1 f,filledPoissonCoordinates_compatible hα hα1 f⟩

theorem norm_filledPoissonCompatibleJet_le {α : ℝ≥0}
    (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α) :
    ‖filledPoissonCompatibleJet hα hα1 f‖ ≤ poissonC2HolderConstant α*‖f‖ := by
  let U := poissonC2HolderCLM hα hα1 f
  have htuple : ‖U‖ ≤ poissonC2HolderConstant α*‖f‖ :=
    ((poissonC2HolderCLM hα hα1).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right (norm_poissonC2HolderCLM_le hα hα1) (norm_nonneg f))
  have hpi : ‖filledPoissonCompatibleJet hα hα1 f‖ ≤ ‖U‖ := by
    apply norm_filledC2HolderJet_le _ (norm_nonneg U)
    intro i
    fin_cases i
    · exact norm_fst_le U
    · exact (norm_fst_le U.2).trans (norm_snd_le U)
    · exact (norm_fst_le U.2.2).trans ((norm_snd_le U.2).trans (norm_snd_le U))
    · exact (norm_fst_le U.2.2.2).trans ((norm_snd_le U.2.2).trans
        ((norm_snd_le U.2).trans (norm_snd_le U)))
    · exact (norm_fst_le U.2.2.2.2).trans ((norm_snd_le U.2.2.2).trans
        ((norm_snd_le U.2.2).trans ((norm_snd_le U.2).trans (norm_snd_le U))))
    · exact (norm_snd_le U.2.2.2.2).trans ((norm_snd_le U.2.2.2).trans
        ((norm_snd_le U.2.2).trans ((norm_snd_le U.2).trans (norm_snd_le U))))
  exact hpi.trans htuple


end Steklov.Realization.Analytic
