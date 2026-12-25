module

public import SteklovLean.Realization.Finite.FiniteForceDerivativeExpansion

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Actual radial derivative in the ORIGINAL native own regular chart. -/
theorem interiorCylinderPoleRegularChart_hasDerivAt_radial {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0) (p : InteriorCylinderPole c) :
    HasDerivAt (fun t : ℝ => interiorCylinderPoleRegularChart c p (t,0))
      ((1+deriv (selfForceR1 c) p.1.1)/2) p.1.1 := by
  have he : (fun t : ℝ => interiorCylinderPoleRegularChart c p (t,0)) =ᶠ[𝓝 (p.1.1 : ℝ)]
      (fun t => interiorPoleRegularPartLift c p.1.1 (t,0)) := by
    filter_upwards [Ioi_mem_nhds p.2] with t ht
    have ht' : Real.artanh c < t := ht
    rw [interiorCylinderPoleRegularChart,dite_eq_left ht'.le]
    exact interiorCylinderPoleRegularPart_native_angle_lift c p ⟨t,ht'.le⟩
      ⟨neg_neg_of_pos Real.pi_pos,Real.pi_pos.le⟩
  exact (interiorPoleRegularPartLift_hasDerivAt_radial hc hc1 hd p.2).congr_of_eventuallyEq he

/-- Actual angular derivative in the ORIGINAL own regular chart vanishes. -/
theorem interiorCylinderPoleRegularChart_hasDerivAt_angular {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0) (p : InteriorCylinderPole c) :
    HasDerivAt (fun phi : ℝ => interiorCylinderPoleRegularChart c p (p.1.1,phi)) 0 0 := by
  have he : (fun phi : ℝ => interiorCylinderPoleRegularChart c p (p.1.1,phi)) =ᶠ[𝓝 (0 : ℝ)]
      (fun phi => interiorPoleRegularPartLift c p.1.1 (p.1.1,phi)) := by
    filter_upwards [Ioo_mem_nhds (neg_neg_of_pos Real.pi_pos) Real.pi_pos] with phi hphi
    rw [interiorCylinderPoleRegularChart,dite_eq_left p.2.le]
    exact interiorCylinderPoleRegularPart_native_angle_lift c p ⟨p.1.1,p.2.le⟩ ⟨hphi.1,hphi.2.le⟩
  exact (interiorPoleRegularPartLift_hasDerivAt_angular hc hc1 hd p.2).congr_of_eventuallyEq he

variable {c : ℝ} {I J : Type*} [Fintype I] [Fintype J]
local instance localInstance_beafd2f8_1 : DecidableEq I := Classical.decEq I

/-- EXACT original radial force decomposition: own regular differentiation
and the source -w/2 correction give (1-w+R1')/2. -/
theorem finiteDoublingFullRadialForce_self_reduced
    (hc : (1/2 : ℝ) ≤ c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (d : ℝ) (A : FiniteDoublingData c I J)
    (hinj : Function.Injective (fun i => (A.fullPole i).1)) (i : I)
    (ht : Real.artanh c+1 < ((A.fullPole i).1.1 : ℝ)) (hw : A.fullWeight i ≠ 0) :
    finiteDoublingFullRadialForce d A i =
      (A.background/d*deriv (upsilon c) (A.fullPole i).1.1 +
      (∑ j, A.boundaryWeight j*deriv (fun t : ℝ => boundaryCylinderPolePullback c (A.boundaryAngle j) t
        (Real.Angle.toReal (((A.fullPole i).1.2 : Real.Angle)-(A.boundaryAngle j : Real.Angle))+0)) (A.fullPole i).1.1) +
      (∑ k ∈ Finset.univ.erase i, A.fullWeight k*deriv (fun t : ℝ =>
        interiorCylinderPoleChart c (A.fullPole k) (A.fullPole i).1.2 (t,0)) (A.fullPole i).1.1))/A.fullWeight i +
      (1-radialW (A.fullPole i).1.1+deriv (selfForceR1 c) (A.fullPole i).1.1)/2 := by
  have hcpos : 0 < c := by linarith
  unfold finiteDoublingFullRadialForce
  rw [finiteDoublingFullRegularLift_deriv_radial_expansion hc hc1 hd d A hinj i ht,
    (interiorCylinderPoleRegularChart_hasDerivAt_radial hcpos hc1 hd (A.fullPole i)).deriv]
  field_simp
  ring

/-- EXACT original angular force decomposition: the own regular term and
constant background vanish by genuine derivative theorems. -/
theorem finiteDoublingFullAngularForce_self_reduced
    (hc : (1/2 : ℝ) ≤ c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (d : ℝ) (A : FiniteDoublingData c I J)
    (hinj : Function.Injective (fun i => (A.fullPole i).1)) (i : I)
    (ht : Real.artanh c+1 ≤ ((A.fullPole i).1.1 : ℝ)) :
    finiteDoublingFullAngularForce d A i =
      ((∑ j, A.boundaryWeight j*deriv (fun phi : ℝ => boundaryCylinderPolePullback c (A.boundaryAngle j) (A.fullPole i).1.1
        (Real.Angle.toReal (((A.fullPole i).1.2 : Real.Angle)-(A.boundaryAngle j : Real.Angle))+phi)) 0) +
      (∑ k ∈ Finset.univ.erase i, A.fullWeight k*deriv (fun phi : ℝ =>
        interiorCylinderPoleChart c (A.fullPole k) (A.fullPole i).1.2 ((A.fullPole i).1.1,phi)) 0))/A.fullWeight i := by
  have hcpos : 0 < c := by linarith
  unfold finiteDoublingFullAngularForce
  rw [finiteDoublingFullRegularLift_deriv_angular_expansion hc hc1 hd d A hinj i ht,
    (interiorCylinderPoleRegularChart_hasDerivAt_angular hcpos hc1 hd (A.fullPole i)).deriv]
  simp only [mul_zero,add_zero]

end SteklovLean.Realization.Finite


