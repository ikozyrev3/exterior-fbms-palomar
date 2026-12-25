module

public import SteklovLean.Realization.Analytic.PoissonClosedHessianWithin

@[expose] public section

/-! The controlled Sources equal the ACTUAL Hessian-within through the
closed circle, by equality of continuous objects on the dense interior. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_1fe5d533_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem continuous_closedRadial_eq (F G : HoleClosedRadialInterval → ℝ)
    (hF : Continuous F) (hG : Continuous G) (he : ∀ r, 1<r.val → F r=G r)
    (r : HoleClosedRadialInterval) : F r=G r := by
  let P := projIcc (1 : ℝ) 2 (by norm_num : (1 : ℝ)≤2)
  have hP : Continuous P := continuous_projIcc
  have hI : EqOn (F ∘ P) (G ∘ P) (Ioo (1 : ℝ) 2) := by
    intro t ht
    have hmem : t∈Icc (1 : ℝ) 2 := ⟨ht.1.le,ht.2.le⟩
    dsimp only [Function.comp_def,P]
    rw [projIcc_of_mem (by norm_num : (1 : ℝ)≤2) hmem]
    exact he _ ht.1
  have hc := hI.closure (hF.comp hP) (hG.comp hP)
  rw [closure_Ioo (by norm_num : (1 : ℝ)≠2)] at hc
  have h := hc r.property
  dsimp only [Function.comp_def,P] at h
  simpa only [projIcc_of_mem (by norm_num : (1 : ℝ)≤2) r.property] using h

theorem holePhysicalCartesianHessianSource_within_closed {R : ℝ} (hR : 0<R) {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (r : HoleClosedRadialInterval) (x : ℝ) (i : Fin 3) :
    let H := holePoissonClosedHessian R f (R • realPolarPoint r.val x)
    values (holeClosedPhysicalCartesianHessianSource hR hα hα1 f i)
      (holePhysicalAnnulusHomeomorph hR (r,(x : AddCircle (2*Real.pi))))=
      (![R^2*H (1,0) (1,0),R^2*H (1,0) (0,1),R^2*H (0,1) (0,1)] : Fin 3 → ℝ) i := by
  let m := fun t : HoleClosedRadialInterval => R • realPolarPoint t.val x
  have hm : Continuous m := by dsimp only [m,realPolarPoint]; fun_prop
  have hmap : MapsTo m univ (closedPhysicalCircleExterior R) := by
    intro t _
    change R≤‖Complex.equivRealProdCLM.symm (R • realPolarPoint t.val x)‖
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hR,complex_encode_realPolarPoint,
      norm_polarComplexBase (by have ht := t.property.1; linarith : 0<t.val) x]
    exact le_mul_of_one_le_right hR.le t.property.1
  have hH : Continuous (fun t => holePoissonClosedHessian R f (m t)) := by
    exact (continuousOn_holePoissonClosedHessian hR hα hα1 f).comp_continuous hm (fun t => hmap (mem_univ t))
  let G := fun t : HoleClosedRadialInterval =>
    let H := holePoissonClosedHessian R f (m t)
    (![R^2*H (1,0) (1,0),R^2*H (1,0) (0,1),R^2*H (0,1) (0,1)] : Fin 3 → ℝ) i
  have hG : Continuous G := by
    fin_cases i
    all_goals exact continuous_const.mul ((hH.clm_apply continuous_const).clm_apply continuous_const)
  let Q := holeClosedCartesianHessianSources hα hα1 f i
  have hQ : Continuous (fun t : HoleClosedRadialInterval => values Q (t,(x : AddCircle (2*Real.pi)))) :=
    (values Q).continuous.comp (continuous_id.prodMk continuous_const)
  have he (t : HoleClosedRadialInterval) (ht : 1<t.val) :
      values Q (t,(x : AddCircle (2*Real.pi)))=G t := by
    have h := holePhysicalCartesianHessianSource_within_interior hR hα hα1 f t ht x i
    dsimp only at h
    unfold holeClosedPhysicalCartesianHessianSource at h
    rw [holePhysicalSource_values] at h
    exact h
  have h := continuous_closedRadial_eq _ G hQ hG he r
  dsimp only
  unfold holeClosedPhysicalCartesianHessianSource
  rw [holePhysicalSource_values]
  exact h

end Steklov.Realization.Analytic
