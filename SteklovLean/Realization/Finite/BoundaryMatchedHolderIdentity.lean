module

public import SteklovLean.Realization.Finite.BoundaryForcePhysicalJetIdentity
public import SteklovLean.Realization.Finite.BoundaryPhysicalGapIdentity
public import SteklovLean.Realization.Finite.BoundaryVerticalPhysicalPole

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- Exact decomposition of the force-centered physical remainder into
the four fields controlled separately on closed half-annuli. -/
theorem finiteDoublingVerticalHalfGap_four_remainders {c τ d : ℝ} {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq J]
    (hc : 1/2 ≤ c) (hc1 : c < 1) (hτ : 0 < τ) (hd : d ≠ 0)
    (A : FiniteDoublingData c I J) (j : J) (hw : 0 < A.boundaryWeight j)
    (hh : finiteDoublingBoundaryHeightResidual (d*Real.log τ) d A j = 0)
    (hinj : Injective A.boundaryAngle)
    (ht : ∀ i, Real.artanh c+1 ≤ ((A.fullPole i).1.1 : ℝ))
    (ψ : {k : J // k ≠ j} → ℝ)
    (hphase : ∀ k, A.boundaryAngle k.1+(ψ k : AddCircle (2*Real.pi)) = A.boundaryAngle j)
    (x u : ℝ × ℝ) (hu : 0 ≤ u.1) (hx : x ≠ 0) :
    let θ := A.boundaryAngle j
    let v := fun k : {k : J // k ≠ j} => A.boundaryAngle k.1
    let wt := fun k : {k : J // k ≠ j} => A.boundaryWeight k.1
    let Vb := nativeSeparatedBoundarySum (c := c) θ v wt
    let Vi := nativeInteriorBoundarySum θ A.fullPole A.fullWeight
    let Tb := ∑ k, wt k*deriv (fun y => boundaryCylinderPolePullback c (v k) (Real.artanh c) y) (ψ k)
    let Ti := ∑ i, A.fullWeight i*deriv (fun y =>
      interiorCylinderPolePullback c (A.fullPole i) (Real.artanh c) y)
      (Real.Angle.toReal (θ-(A.fullPole i).1.2))
    let N := nativeBoundaryVerticalDenom c (Real.Angle.toReal θ) u
    let a := τ*A.boundaryWeight j
    finiteDoublingVerticalHalfGapPullback (Real.Angle.toReal θ) τ d A u -
      a*Real.log (2*physicalRadiusFlatDisplacement x/a) -
      a*boundaryPoleNativeHalfTail 1 x -
      (a*c⁻¹*finiteDoublingBoundaryForce d A j)*x.2 =
      a*verticalPolePhysicalRemainder c θ x u +
      τ*(A.background/d)*(N*upsilon c (Real.artanh c+u.1)-1) +
      τ*(N*Vb u-(Vb 0+(c⁻¹*Tb)*x.2)) +
      τ*(N*Vi u-(Vi 0+(c⁻¹*Ti)*x.2)) := by
  intro θ v wt Vb Vi Tb Ti N a
  have hR := (norm_pos_iff.mpr hx).trans_le (physicalRadiusFlatDisplacement_norm_bounds x).1
  have hm := finiteDoublingBoundaryHeight_matched_log (by linarith : 0 < c) hc1 hτ hd A j hw hh
    hR (boundaryPoleNativeHalfTail 1 x)
  have hj := finiteDoublingBoundaryForce_eq_nativePhysicalJet (d := d) hc hc1 A hinj ht j
    hw.ne' ψ hphase
  change Tb+Ti = A.boundaryWeight j*finiteDoublingBoundaryForce d A j at hj
  have hg := finiteDoublingVerticalHalfGap_eq_all_native_sources τ d A j u hu
  change finiteDoublingVerticalHalfGapPullback (Real.Angle.toReal θ) τ d A u =
    τ*(N*(A.boundaryWeight j*boundaryCylinderPolePullback c θ (Real.artanh c+u.1) u.2+
      Vb u+Vi u+(A.background/d)*upsilon c (Real.artanh c+u.1))) at hg
  change τ*(A.boundaryWeight j*(Real.log (physicalRadiusFlatDisplacement x)-Real.log c+
    boundaryPoleNativeHalfTail 1 x+boundaryCylinderPoleRegularPart c θ (boundaryCylinderPoint c θ))+
    A.background/d+Vb 0+Vi 0) =
      a*Real.log (2*physicalRadiusFlatDisplacement x/a)+a*boundaryPoleNativeHalfTail 1 x at hm
  rw [hg,sub_sub _ _ (a*boundaryPoleNativeHalfTail 1 x),← hm]
  change _ = a*(N*boundaryCylinderPolePullback c θ (Real.artanh c+u.1) u.2 -
    Real.log (physicalRadiusFlatDisplacement x)+Real.log c-boundaryPoleNativeHalfTail 1 x-
    boundaryCylinderPoleRegularPart c θ (boundaryCylinderPoint c θ)) + _ + _ + _
  unfold a
  linear_combination τ*c⁻¹*x.2*hj


end SteklovLean.Realization.Finite
