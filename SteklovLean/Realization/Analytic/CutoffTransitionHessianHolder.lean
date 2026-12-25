module

public import SteklovLean.Realization.Analytic.CutoffGlobalHolderBounds
public import SteklovLean.Realization.Analytic.HalfLiftHessianHolder
public import SteklovLean.Realization.Analytic.HessianProductDifferences
public import SteklovLean.Realization.Analytic.PoissonFarClosedHessian
public import SteklovLean.Realization.Analytic.PoissonTransitionLowerHolder

@[expose] public section

/-! Full actual cutoff Hessian Holder decay across the closed transition
annulus. The fixed constant is independent of radius, geometry and data. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_3c1be8d4_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem holeFixedCutoff_transition_hessian_holder :
    ∃ K : ℝ, 0≤K ∧ ∀ {R : ℝ}, 0<R → 2*R<1 →
      ∀ {α : ℝ≥0}, 0<(α : ℝ) → (α : ℝ)<1 →
      ∀ f : CircleC2Jet α, (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0 →
      ∀ (r s : HoleClosedRadialInterval) (x y : ℝ),
      ‖holeFixedCutoffClosedHessian R f (realPolarPoint r.val x)-
        holeFixedCutoffClosedHessian R f (realPolarPoint s.val y)‖≤
        K*(1+Real.pi^(α : ℝ))*poissonC2HolderConstant α*R*‖f‖*
          dist (holePhysicalAnnulusHomeomorph (by norm_num : (0:ℝ)<1) (r,(x : AddCircle (2*Real.pi))))
            (holePhysicalAnnulusHomeomorph (by norm_num : (0:ℝ)<1) (s,(y : AddCircle (2*Real.pi))))^(α : ℝ) := by
  obtain ⟨B,hB,hbounds,hholder⟩ := holeCartesianCutoff_global_holder_bounds
  refine ⟨7000000*B,by positivity,?_⟩
  intro R hR hsmall α hα hα1 f hf r s x y
  let p := realPolarPoint r.val x
  let q := realPolarPoint s.val y
  let A := poissonC2HolderConstant α*R*‖f‖
  let E := 1+Real.pi^(α : ℝ)
  let D := dist (holePhysicalAnnulusHomeomorph (by norm_num : (0:ℝ)<1) (r,(x : AddCircle (2*Real.pi))))
    (holePhysicalAnnulusHomeomorph (by norm_num : (0:ℝ)<1) (s,(y : AddCircle (2*Real.pi))))
  let z := D^(α : ℝ)
  have hP : 0≤poissonC2HolderConstant α :=
    (norm_nonneg _).trans (norm_poissonC2HolderCLM_le hα hα1)
  have hA : 0≤A := by dsimp only [A]; positivity
  have hz : 0≤z := Real.rpow_nonneg dist_nonneg _
  have hE : 1≤E := by
    dsimp only [E]
    linarith [Real.rpow_nonneg Real.pi_pos.le (α : ℝ)]
  have hp (t : HoleClosedRadialInterval) (v : ℝ) :
      R<‖Complex.equivRealProdCLM.symm (realPolarPoint t.val v)‖ := by
    rw [complex_encode_realPolarPoint,norm_polarComplexBase (by linarith [t.property.1] : 0<t.val)]
    linarith [t.property.1]
  have hdist : dist p q≤D := by
    dsimp only [D]
    rw [Subtype.dist_eq,holePhysicalAnnulusPoint_eq_encodeScaledPolar,
      holePhysicalAnnulusPoint_eq_encodeScaledPolar]
    simp only [one_smul]
    exact realProd_dist_le_complex_dist p q
  have hpow : dist p q^(α : ℝ)≤z := Real.rpow_le_rpow dist_nonneg hdist α.coe_nonneg
  obtain ⟨hc0,hc1,hc2⟩ := hholder α hα1.le p q
  have hχ : |holeCartesianCutoffMultiplier p-holeCartesianCutoffMultiplier q|≤B*z :=
    hc0.trans (mul_le_mul_of_nonneg_left hpow hB)
  have hDχ : ‖fderiv ℝ holeCartesianCutoffMultiplier p-fderiv ℝ holeCartesianCutoffMultiplier q‖≤B*z :=
    hc1.trans (mul_le_mul_of_nonneg_left hpow hB)
  have hHχ : ‖fderiv ℝ (fderiv ℝ holeCartesianCutoffMultiplier) p-
      fderiv ℝ (fderiv ℝ holeCartesianCutoffMultiplier) q‖≤B*z :=
    hc2.trans (mul_le_mul_of_nonneg_left hpow hB)
  obtain ⟨hχp,hDχp,hHχp⟩ := hbounds p
  obtain ⟨hχq,hDχq,hHχq⟩ := hbounds q
  have hv (t : HoleClosedRadialInterval) (v : ℝ) :
      |holeCartesianPoissonValue R f.val.1 (realPolarPoint t.val v)|≤24*A ∧
      ‖fderiv ℝ (holeCartesianPoissonValue R f.val.1) (realPolarPoint t.val v)‖≤192*A := by
    have hh := holePoissonTransition_value_gradient_bound hR hsmall hα hα1 f hf t v
    exact ⟨hh.1.trans_eq (by dsimp only [A]; ring),hh.2.trans_eq (by dsimp only [A]; ring)⟩
  obtain ⟨hup,hDup⟩ := hv r x
  obtain ⟨huq,hDuq⟩ := hv s y
  have hHu (t : HoleClosedRadialInterval) (v : ℝ) :
      ‖holePoissonClosedHessian R f (realPolarPoint t.val v)‖≤3145728*A := by
    have hh := holePoissonFarClosedHessian_bound hR (by linarith : R<(1:ℝ)) hα hα1 f hf t v
    simp only [one_pow,one_smul,div_one] at hh
    exact hh.trans_eq (by dsimp only [A]; ring)
  have hHup := hHu r x
  have hHuq := hHu s y
  have huDiff : |holeCartesianPoissonValue R f.val.1 p-holeCartesianPoissonValue R f.val.1 q|≤12*E*A*z :=
    (holePoissonTransition_value_holder hR (by linarith : R<1) hα hα1 f hf r s x y).trans_eq
      (by dsimp only [E,A,z,D]; ring)
  have hDuDiff : ‖fderiv ℝ (holeCartesianPoissonValue R f.val.1) p-
      fderiv ℝ (holeCartesianPoissonValue R f.val.1) q‖≤768*E*A*z :=
    (holePoissonTransition_gradient_holder hR (by linarith : R<1) hα hα1 f hf r s x y).trans_eq
      (by dsimp only [E,A,z,D]; ring)
  have hHuDiff : ‖holePoissonClosedHessian R f p-holePoissonClosedHessian R f q‖≤3145728*E*A*z := by
    have hh := holePoissonFarClosedHessian_holder hR (by linarith : R<(1:ℝ)) hα hα1 f hf r s x y
    simp only [Real.one_rpow,one_pow,one_smul,div_one,one_mul] at hh
    exact hh.trans_eq (by dsimp only [E,A,z,D]; ring)
  rw [holeFixedCutoffClosedHessian_product_eq hR hα hα1 f p (hp r x),
    holeFixedCutoffClosedHessian_product_eq hR hα hα1 f q (hp s y),
    ← holePoissonClosedHessian_interior f p (hp r x),← holePoissonClosedHessian_interior f q (hp s y)]
  apply (norm_hessian_product_difference_le _ _ _ _ _ _ _ _ _ _ _ _).trans
  calc
    _ ≤ ((B*z)*(3145728*A)+B*(3145728*E*A*z))+
        ((B*z)*(192*A)+B*(768*E*A*z))+
        ((12*E*A*z)*B+(24*A)*(B*z))+
        ((768*E*A*z)*B+(192*A)*(B*z)) := by gcongr
    _ = (3146136+3147276*E)*B*A*z := by ring
    _ ≤ (7000000*E)*B*A*z := by gcongr; nlinarith
    _ = _ := by dsimp only [E,A,z,D]; ring

end Steklov.Realization.Analytic
