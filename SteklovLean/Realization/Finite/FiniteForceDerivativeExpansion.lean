module

public import SteklovLean.Realization.Finite.FiniteInteriorForceDerivatives

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency true
variable {c : ℝ} {I J : Type*} [Fintype I] [Fintype J]
local instance localInstance_8b621f39_1 : DecidableEq I := Classical.decEq I

/-- Exact radial derivative of the ORIGINAL finite regular lift, with genuine
termwise differentiability proved and the source held fixed. -/
theorem finiteDoublingFullRegularLift_deriv_radial_expansion
    (hc : (1/2 : ℝ) ≤ c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (d : ℝ) (A : FiniteDoublingData c I J)
    (hinj : Function.Injective (fun i => (A.fullPole i).1)) (i : I)
    (ht : Real.artanh c+1 < ((A.fullPole i).1.1 : ℝ)) :
    deriv (fun t : ℝ => finiteDoublingFullRegularLift d A i t 0) (A.fullPole i).1.1 =
      A.background/d*deriv (upsilon c) (A.fullPole i).1.1 +
      (∑ j, A.boundaryWeight j*deriv (fun t : ℝ => boundaryCylinderPolePullback c (A.boundaryAngle j) t
        (Real.Angle.toReal (((A.fullPole i).1.2 : Real.Angle)-(A.boundaryAngle j : Real.Angle))+0)) (A.fullPole i).1.1) +
      (∑ k ∈ Finset.univ.erase i, A.fullWeight k*deriv (fun t : ℝ =>
        interiorCylinderPoleChart c (A.fullPole k) (A.fullPole i).1.2 (t,0)) (A.fullPole i).1.1) +
      A.fullWeight i*deriv (fun t : ℝ => interiorCylinderPoleRegularChart c (A.fullPole i) (t,0)) (A.fullPole i).1.1 := by
  classical
  have hcpos : 0 < c := by linarith
  let s : ℝ := (A.fullPole i).1.1
  have hbase : DifferentiableAt ℝ (fun t : ℝ => A.background/d*upsilon c t) s :=
    ((upsilon_contDiff c).differentiable (by simp) s).const_mul _
  have hBterms : ∀ j ∈ (Finset.univ : Finset J), DifferentiableAt ℝ (fun t : ℝ => A.boundaryWeight j * boundaryCylinderPolePullback c (A.boundaryAngle j) t (Real.Angle.toReal (((A.fullPole i).1.2 : Real.Angle)-(A.boundaryAngle j : Real.Angle))+0)) s := by
    intro j hj
    exact (boundaryCylinderPolePullback_differentiableAt_radial hc hc1 ht _ _).const_mul _
  have hB : DifferentiableAt ℝ (fun t : ℝ => ∑ j, A.boundaryWeight j *
      boundaryCylinderPolePullback c (A.boundaryAngle j) t
        (Real.Angle.toReal (((A.fullPole i).1.2 : Real.Angle)-(A.boundaryAngle j : Real.Angle))+(0 : ℝ))) s := DifferentiableAt.fun_sum hBterms
  have hIterms : ∀ i' ∈ Finset.univ.erase i, DifferentiableAt ℝ (fun t : ℝ => A.fullWeight i' * interiorCylinderPoleChart c (A.fullPole i') (A.fullPole i).1.2 (t,0)) s := by
    intro i' hi
    have hC := finiteDoubling_other_full_chart_contDiffAt hcpos hc1 hd A hinj (Finset.mem_erase.mp hi).1
    exact ((hC.differentiableAt (by simp)).comp s
      (show DifferentiableAt ℝ (fun t : ℝ => (t,(0 : ℝ))) s by fun_prop)).const_mul _
  have hI : DifferentiableAt ℝ (fun t : ℝ => ∑ i' ∈ Finset.univ.erase i,
      A.fullWeight i' * interiorCylinderPoleChart c (A.fullPole i') (A.fullPole i).1.2 (t,0)) s := DifferentiableAt.fun_sum hIterms
  have hown : DifferentiableAt ℝ (fun t : ℝ =>
      A.fullWeight i * interiorCylinderPoleRegularChart c (A.fullPole i) (t,0)) s := by
    have hC := interiorCylinderPoleRegularChart_contDiffAt hcpos hc1 hd (A.fullPole i)
    exact ((hC.differentiableAt (by simp)).comp s
      (show DifferentiableAt ℝ (fun t : ℝ => (t,(0 : ℝ))) s by fun_prop)).const_mul _
  have he : (fun t : ℝ => finiteDoublingFullRegularLift d A i t 0) =ᶠ[𝓝 s]
      (fun t => finiteDoublingFullLocalSum d A i (t,0)) := by
    have hs : Real.artanh c < s := (A.fullPole i).2
    filter_upwards [Ioi_mem_nhds hs] with t ht'
    exact finiteDoublingFullRegularLift_eq_localSum d A i ht'.le 0
  rw [he.deriv_eq]
  unfold finiteDoublingFullLocalSum
  dsimp only
  have hder := (((hbase.hasDerivAt.fun_add hB.hasDerivAt).fun_add hI.hasDerivAt).fun_add hown.hasDerivAt).deriv
  rw [hder,deriv_fun_sum hBterms,deriv_fun_sum hIterms]
  simp only [deriv_const_mul_field]
  rfl

/-- Exact angular derivative of the ORIGINAL finite regular lift. The
constant background disappears; the own regular term stays explicit. -/
theorem finiteDoublingFullRegularLift_deriv_angular_expansion
    (hc : (1/2 : ℝ) ≤ c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (d : ℝ) (A : FiniteDoublingData c I J)
    (hinj : Function.Injective (fun i => (A.fullPole i).1)) (i : I)
    (ht : Real.artanh c+1 ≤ ((A.fullPole i).1.1 : ℝ)) :
    deriv (fun phi : ℝ => finiteDoublingFullRegularLift d A i (A.fullPole i).1.1 phi) 0 =
      (∑ j, A.boundaryWeight j*deriv (fun phi : ℝ => boundaryCylinderPolePullback c (A.boundaryAngle j) (A.fullPole i).1.1
        (Real.Angle.toReal (((A.fullPole i).1.2 : Real.Angle)-(A.boundaryAngle j : Real.Angle))+phi)) 0) +
      (∑ k ∈ Finset.univ.erase i, A.fullWeight k*deriv (fun phi : ℝ =>
        interiorCylinderPoleChart c (A.fullPole k) (A.fullPole i).1.2 ((A.fullPole i).1.1,phi)) 0) +
      A.fullWeight i*deriv (fun phi : ℝ => interiorCylinderPoleRegularChart c (A.fullPole i) ((A.fullPole i).1.1,phi)) 0 := by
  classical
  have hcpos : 0 < c := by linarith
  let s : ℝ := (A.fullPole i).1.1
  have hbase : DifferentiableAt ℝ (fun _ : ℝ => A.background/d*upsilon c s) 0 := differentiableAt_const _
  have hBterms : ∀ j ∈ (Finset.univ : Finset J), DifferentiableAt ℝ (fun phi : ℝ => A.boundaryWeight j * boundaryCylinderPolePullback c (A.boundaryAngle j) s (Real.Angle.toReal (((A.fullPole i).1.2 : Real.Angle)-(A.boundaryAngle j : Real.Angle))+phi)) 0 := by
    intro j hj
    let theta := Real.Angle.toReal (((A.fullPole i).1.2 : Real.Angle)-(A.boundaryAngle j : Real.Angle))
    have hp := boundaryCylinderPolePullback_differentiableAt_angular hc hc1 ht (A.boundaryAngle j) (theta+(0 : ℝ))
    exact (hp.comp 0 (show DifferentiableAt ℝ (fun phi : ℝ => theta+phi) 0 by fun_prop)).const_mul _
  have hB : DifferentiableAt ℝ (fun phi : ℝ => ∑ j, A.boundaryWeight j *
      boundaryCylinderPolePullback c (A.boundaryAngle j) s
        (Real.Angle.toReal (((A.fullPole i).1.2 : Real.Angle)-(A.boundaryAngle j : Real.Angle))+phi)) 0 := DifferentiableAt.fun_sum hBterms
  have hIterms : ∀ i' ∈ Finset.univ.erase i, DifferentiableAt ℝ (fun phi : ℝ => A.fullWeight i' * interiorCylinderPoleChart c (A.fullPole i') (A.fullPole i).1.2 (s,phi)) 0 := by
    intro i' hi
    have hC := finiteDoubling_other_full_chart_contDiffAt hcpos hc1 hd A hinj (Finset.mem_erase.mp hi).1
    exact ((hC.differentiableAt (by simp)).comp 0
      (show DifferentiableAt ℝ (fun phi : ℝ => (s,phi)) 0 by fun_prop)).const_mul _
  have hI : DifferentiableAt ℝ (fun phi : ℝ => ∑ i' ∈ Finset.univ.erase i,
      A.fullWeight i' * interiorCylinderPoleChart c (A.fullPole i') (A.fullPole i).1.2 (s,phi)) 0 := DifferentiableAt.fun_sum hIterms
  have hown : DifferentiableAt ℝ (fun phi : ℝ =>
      A.fullWeight i * interiorCylinderPoleRegularChart c (A.fullPole i) (s,phi)) 0 := by
    have hC := interiorCylinderPoleRegularChart_contDiffAt hcpos hc1 hd (A.fullPole i)
    exact ((hC.differentiableAt (by simp)).comp 0
      (show DifferentiableAt ℝ (fun phi : ℝ => (s,phi)) 0 by fun_prop)).const_mul _
  have he : (fun phi : ℝ => finiteDoublingFullRegularLift d A i s phi) =ᶠ[𝓝 (0 : ℝ)]
      (fun phi => finiteDoublingFullLocalSum d A i (s,phi)) :=
    Filter.Eventually.of_forall (finiteDoublingFullRegularLift_eq_localSum d A i (A.fullPole i).2.le)
  rw [he.deriv_eq]
  unfold finiteDoublingFullLocalSum
  dsimp only
  have hder := (((hbase.hasDerivAt.fun_add hB.hasDerivAt).fun_add hI.hasDerivAt).fun_add hown.hasDerivAt).deriv
  rw [hder,deriv_fun_sum hBterms,deriv_fun_sum hIterms]
  simp only [deriv_const_mul_field,deriv_const,mul_zero,zero_add]
  rfl

end SteklovLean.Realization.Finite


