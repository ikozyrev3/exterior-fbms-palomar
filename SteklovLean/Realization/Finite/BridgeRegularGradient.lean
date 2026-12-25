module

public import SteklovLean.Realization.Finite.BridgeRegularCoordinates

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite.BridgeScale

/-- The two coordinate components of the chart derivative are the
literal radial and angular derivatives of the pole-centred regular field. -/
theorem full_chart_derivative_components {d : ℝ} {I J : Type*} [Fintype I] [Fintype J]
    (A : FiniteDoublingData (realizationCriticalParameter d) I J) (i : I)
    (x : ℝ × ℝ) (hangle : (A.fullPole i).1.2 = (x.2 : AddCircle (2*Real.pi)))
    (hheight : ((A.fullPole i).1.1 : ℝ) = realizationCriticalHeight d+x.1)
    (hf : DifferentiableAt ℝ (finiteDoublingFullRegularPartChartLift d A i) x) :
    let L := fderiv ℝ (finiteDoublingFullRegularPartChartLift d A i) x
    L (1,0) = deriv (fun t => finiteDoublingFullRegularLift d A i ((A.fullPole i).1.1+t) 0) 0 ∧
    L (0,1) = deriv (fun t => finiteDoublingFullRegularLift d A i (A.fullPole i).1.1 t) 0 := by
  intro L
  have h1a := ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ))).const_add x
  have h1b : HasDerivAt (fun t : ℝ => x+(t,0)) (1,0) 0 := by simpa using h1a
  have hfa : HasFDerivAt (finiteDoublingFullRegularPartChartLift d A i)
      (fderiv ℝ (finiteDoublingFullRegularPartChartLift d A i) x) (x+(0,0)) := by simpa only [show ((0,0) : ℝ × ℝ) = 0 from rfl, add_zero] using hf.hasFDerivAt
  have h1 := hfa.comp_hasDerivAt (0:ℝ) h1b
  have h2a := ((hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (hasDerivAt_id (0:ℝ))).const_add x
  have h2b : HasDerivAt (fun t : ℝ => x+(0,t)) (0,1) 0 := by simpa using h2a
  have h2 := hfa.comp_hasDerivAt (0:ℝ) h2b
  constructor
  · apply Eq.symm
    apply HasDerivAt.deriv
    convert h1 using 1
    funext t
    simpa using (full_chart_lift_eq A i x hangle hheight (t,0)).symm
  · apply Eq.symm
    apply HasDerivAt.deriv
    convert h2 using 1
    funext t
    simpa using (full_chart_lift_eq A i x hangle hheight (0,t)).symm

/-- The full linear functional is determined by the two force residuals,
including the radial logarithmic correction. -/
theorem full_chart_derivative_force {d τ : ℝ} {I J : Type*} [Fintype I] [Fintype J]
    (A : FiniteDoublingData (realizationCriticalParameter d) I J) (i : I)
    (x : ℝ × ℝ) (hangle : (A.fullPole i).1.2 = (x.2 : AddCircle (2*Real.pi)))
    (hheight : ((A.fullPole i).1.1 : ℝ) = realizationCriticalHeight d+x.1)
    (hf : DifferentiableAt ℝ (finiteDoublingFullRegularPartChartLift d A i) x)
    (hw : A.fullWeight i ≠ 0) (v : ℝ × ℝ) :
    τ * fderiv ℝ (finiteDoublingFullRegularPartChartLift d A i) x v =
      τ*A.fullWeight i*((finiteDoublingFullRadialForce d A i +
        Real.tanh (A.fullPole i).1.1/2)*v.1 + finiteDoublingFullAngularForce d A i*v.2) := by
  obtain ⟨h1,h2⟩ := full_chart_derivative_components A i x hangle hheight hf
  have hshift := deriv_comp_const_add (fun t => finiteDoublingFullRegularLift d A i t 0) ((A.fullPole i).1.1 : ℝ) 0
  simp only [add_zero] at hshift
  rw [hshift] at h1
  have hv : v = v.1 • ((1,0) : ℝ × ℝ) + v.2 • ((0,1) : ℝ × ℝ) := by ext <;> simp
  conv_lhs => rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h1,h2]
  unfold finiteDoublingFullRadialForce finiteDoublingFullAngularForce radialW
  field_simp
  ring

end SteklovLean.Realization.Finite.BridgeScale


