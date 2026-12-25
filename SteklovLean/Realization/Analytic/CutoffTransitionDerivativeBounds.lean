module

public import SteklovLean.Realization.Analytic.CutoffCartesianProductHessian
public import SteklovLean.Realization.Analytic.HolePhysicalAnnulusGeometry

@[expose] public section

/-! Fixed, radius-independent bounds for the actual Cartesian cutoff
first and second derivatives throughout its closed transition annulus. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_4a43c41e_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def holeUnitAnnulusCartesianMap : C(HoleDyadicCylinder,ℝ×ℝ) :=
  ⟨fun p => Complex.equivRealProdCLM (holePolarMap 1 p),
    Complex.equivRealProdCLM.continuous.comp (holePolarMap 1).continuous⟩

theorem holeUnitAnnulusCartesianMap_polar (r : HoleClosedRadialInterval) (x : ℝ) :
    holeUnitAnnulusCartesianMap (r,(x : AddCircle (2*Real.pi)))=realPolarPoint r.val x := by
  apply Prod.ext
  · change 1*r.val*circleCosine (2*Real.pi) 1 (x : AddCircle (2*Real.pi))=r.val*Real.cos x
    rw [circleFirstCosine_real,one_mul]
  · change 1*r.val*circleSine (2*Real.pi) 1 (x : AddCircle (2*Real.pi))=r.val*Real.sin x
    rw [circleFirstSine_real,one_mul]

theorem holeCartesianCutoff_transition_derivatives_bounded :
    ∃ B : ℝ, 0≤B ∧ ∀ (r : HoleClosedRadialInterval) (x : ℝ),
      ‖fderiv ℝ holeCartesianCutoffMultiplier (realPolarPoint r.val x)‖≤B ∧
      ‖fderiv ℝ (fderiv ℝ holeCartesianCutoffMultiplier) (realPolarPoint r.val x)‖≤B := by
  let m := holeUnitAnnulusCartesianMap
  have hreg (p : HoleDyadicCylinder) : ContDiffAt ℝ 2 holeCartesianCutoffMultiplier (m p) := by
    apply contDiffAt_holeCartesianCutoffMultiplier
    apply norm_pos_iff.mp
    change 0<‖holePolarPoint 1 p.1.val p.2‖
    rw [holePolarPoint_norm (by norm_num : (0:ℝ)≤1) (by linarith [p.1.property.1] : 0≤p.1.val),one_mul]
    linarith [p.1.property.1]
  have hD : Continuous (fun p => fderiv ℝ holeCartesianCutoffMultiplier (m p)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact ((hreg p).continuousAt_fderiv (by norm_num)).comp m.continuous.continuousAt
  have hH : Continuous (fun p => fderiv ℝ (fderiv ℝ holeCartesianCutoffMultiplier) (m p)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (((hreg p).fderiv_right (by norm_num : (1 : ℕ∞ω)+1≤2)).continuousAt_fderiv
      (by norm_num)).comp m.continuous.continuousAt
  obtain ⟨B0,h0⟩ := isCompact_univ.exists_bound_of_continuousOn hD.continuousOn
  obtain ⟨B1,h1⟩ := isCompact_univ.exists_bound_of_continuousOn hH.continuousOn
  refine ⟨max 0 (max B0 B1),le_max_left _ _,?_⟩
  intro r x
  have he : m (r,(x : AddCircle (2*Real.pi)))=realPolarPoint r.val x :=
    holeUnitAnnulusCartesianMap_polar r x
  constructor
  · exact (he ▸ h0 (r,(x : AddCircle (2*Real.pi))) (mem_univ _)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (he ▸ h1 (r,(x : AddCircle (2*Real.pi))) (mem_univ _)).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end Steklov.Realization.Analytic
