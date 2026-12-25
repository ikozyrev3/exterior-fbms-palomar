module

public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Realization.Finite.ExactFullRegularPartChart

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite.BridgeScale

/-- The moving chart and the pole-centred lift represent the same regular
field, with translation by the actual pole height and angle. -/
theorem full_chart_lift_eq {d : ℝ} {I J : Type*} [Fintype I] [Fintype J]
    (A : FiniteDoublingData (realizationCriticalParameter d) I J) (i : I)
    (x : ℝ × ℝ) (hangle : (A.fullPole i).1.2 = (x.2 : AddCircle (2*Real.pi)))
    (hheight : ((A.fullPole i).1.1 : ℝ) = realizationCriticalHeight d+x.1) (v : ℝ × ℝ) :
    finiteDoublingFullRegularPartChartLift d A i (x+v) =
      finiteDoublingFullRegularLift d A i ((A.fullPole i).1.1+v.1) v.2 := by
  unfold finiteDoublingFullRegularPartChartLift finiteDoublingFullRegularLift
  simp only [Prod.fst_add,Prod.snd_add,hheight,hangle,AddCircle.coe_add]
  simp only [add_assoc]


end SteklovLean.Realization.Finite.BridgeScale


