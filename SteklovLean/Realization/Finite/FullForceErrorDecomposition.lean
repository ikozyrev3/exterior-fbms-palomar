module

public import SteklovLean.Realization.Finite.FiniteForceSelfReduction
public import SteklovLean.Realization.Finite.LimitingDoublingResiduals
public import SteklovLean.Realization.Finite.SelfForceSmoothCriticalLimit

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
variable {I J : Type*} [Fintype I] [Fintype J]
local instance localInstance_d65d5068_1 : DecidableEq I := Classical.decEq I

/-- Literal radial component of the ORIGINAL complex limiting force. -/
theorem limitingDoublingFullForce_re_eq (y : FiniteDoublingCoordinates I J) (i : I) :
    (limitingDoublingFullForce y i).re =
      (-doublingBackground y+∑ k ∈ Finset.univ.erase i, doublingFullWeight y k*
        (doublingComplexPoint y i/(doublingComplexPoint y i-doublingComplexPoint y k)).re)/doublingFullWeight y i := by
  simp [limitingDoublingFullForce,mul_div_assoc]

/-- Literal angular component of the ORIGINAL complex force F_t-i*F_theta. -/
theorem limitingDoublingFullForce_neg_im_eq (y : FiniteDoublingCoordinates I J) (i : I) :
    -(limitingDoublingFullForce y i).im =
      -(∑ k ∈ Finset.univ.erase i, doublingFullWeight y k*
        (doublingComplexPoint y i/(doublingComplexPoint y i-doublingComplexPoint y k)).im)/doublingFullWeight y i := by
  simp [limitingDoublingFullForce,mul_div_assoc,neg_div]

/-- COMPLETE original radial force error, with all original denominators,
source-fixed interactions and corrected actual self-force retained exactly. -/
theorem criticalFullRadialForce_error_decomposition {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) (1/2))
    (y : FiniteDoublingCoordinates I J)
    (hdom : ∀ i, Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+doublingOffset y i)
    (hsep : Function.Injective (doublingComplexPoint y)) (i : I)
    (hfar : Real.artanh (realizationCriticalParameter d)+1 < realizationCriticalHeight d+doublingOffset y i)
    (hw : doublingFullWeight y i ≠ 0) :
    let A := criticalFiniteDoublingData d y hdom
    let t := realizationCriticalHeight d+doublingOffset y i
    let q := fun k => doublingComplexPoint y i/(doublingComplexPoint y i-doublingComplexPoint y k)
    finiteDoublingFullRadialForce d A i-(limitingDoublingFullForce y i).re =
      (doublingBackground y*(deriv (upsilon (realizationCriticalParameter d)) t/d+1)+
      (∑ j, doublingBoundaryWeight y j*deriv (fun s : ℝ => boundaryCylinderPolePullback
        (realizationCriticalParameter d) (A.boundaryAngle j) s
        (Real.Angle.toReal (((A.fullPole i).1.2 : Real.Angle)-(A.boundaryAngle j : Real.Angle))+0)) t)+
      (∑ k ∈ Finset.univ.erase i, doublingFullWeight y k*
        (deriv (fun s : ℝ => interiorCylinderPoleChart (realizationCriticalParameter d)
          (A.fullPole k) (A.fullPole i).1.2 (s,0)) t-(q k).re)))/doublingFullWeight y i+
      (interiorPoleRadialSelfForce (realizationCriticalParameter d) t-radialW t/2) := by
  dsimp only
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd.1,by linarith [hd.2]⟩)
  have hcrit : criticality (realizationCriticalParameter d) ≠ 0 := by
    rw [realizationCriticalParameter_criticality (show d ≤ 1 by linarith [hd.2])]
    exact hd.1.ne'
  rw [finiteDoublingFullRadialForce_self_reduced (realizationCriticalParameter_ge_half hd.2.le) hc.2 hcrit
    d _ (criticalFiniteDoublingData_full_injective d y hdom hsep) i hfar hw,
    limitingDoublingFullForce_re_eq,interiorPoleRadialSelfForce_eq hc.1 hc.2 hcrit (hdom i)]
  change _ = _
  simp only [criticalFiniteDoublingData]
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  field_simp
  ring

/-- COMPLETE original angular force error; own/background angular terms
have disappeared by genuine derivative proofs, not symmetry assumptions. -/
theorem criticalFullAngularForce_error_decomposition {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) (1/2))
    (y : FiniteDoublingCoordinates I J)
    (hdom : ∀ i, Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+doublingOffset y i)
    (hsep : Function.Injective (doublingComplexPoint y)) (i : I)
    (hfar : Real.artanh (realizationCriticalParameter d)+1 ≤ realizationCriticalHeight d+doublingOffset y i) :
    let A := criticalFiniteDoublingData d y hdom
    let t := realizationCriticalHeight d+doublingOffset y i
    let q := fun k => doublingComplexPoint y i/(doublingComplexPoint y i-doublingComplexPoint y k)
    finiteDoublingFullAngularForce d A i+(limitingDoublingFullForce y i).im =
      ((∑ j, doublingBoundaryWeight y j*deriv (fun phi : ℝ => boundaryCylinderPolePullback
        (realizationCriticalParameter d) (A.boundaryAngle j) t
        (Real.Angle.toReal (((A.fullPole i).1.2 : Real.Angle)-(A.boundaryAngle j : Real.Angle))+phi)) 0)+
      (∑ k ∈ Finset.univ.erase i, doublingFullWeight y k*
        (deriv (fun phi : ℝ => interiorCylinderPoleChart (realizationCriticalParameter d)
          (A.fullPole k) (A.fullPole i).1.2 (t,phi)) 0+(q k).im)))/doublingFullWeight y i := by
  dsimp only
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd.1,by linarith [hd.2]⟩)
  have hcrit : criticality (realizationCriticalParameter d) ≠ 0 := by
    rw [realizationCriticalParameter_criticality (show d ≤ 1 by linarith [hd.2])]
    exact hd.1.ne'
  have he := limitingDoublingFullForce_neg_im_eq y i
  rw [neg_div] at he
  have him := neg_injective he
  rw [finiteDoublingFullAngularForce_self_reduced (realizationCriticalParameter_ge_half hd.2.le) hc.2 hcrit
    d _ (criticalFiniteDoublingData_full_injective d y hdom hsep) i hfar,him]
  simp only [criticalFiniteDoublingData]
  simp_rw [mul_add,Finset.sum_add_distrib]
  ring

end SteklovLean.Realization.Finite


