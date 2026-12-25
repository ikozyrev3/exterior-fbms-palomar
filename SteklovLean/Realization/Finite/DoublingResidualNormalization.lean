module

public import SteklovLean.Realization.Finite.AnnulusNormalCurvature
public import SteklovLean.Realization.Finite.DoublingFieldRegularization

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 100000

/-- Recover the positive source waist scale from the independent finite
unknown varsigma=d*log(tau). -/
def finiteDoublingWaistScale (varsigma d : ℝ) : ℝ := Real.exp (varsigma/d)

theorem finiteDoublingWaistScale_pos (varsigma d : ℝ) :
    0 < finiteDoublingWaistScale varsigma d := Real.exp_pos _

theorem finiteDoublingWaistScale_scaled_log (varsigma : ℝ) {d : ℝ} (hd : d ≠ 0) :
    d*Real.log (finiteDoublingWaistScale varsigma d) = varsigma := by
  rw [finiteDoublingWaistScale,Real.log_exp]
  field_simp


/-- Exact logarithmic height algebra with POSITIVE physical scale and waists.
The source relation varsigma=d*log(tau) is substituted, not assumed independent. -/
theorem matchingHeightResidual_factor {tau omega lambda : ℝ}
    (htau : 0 < tau) (homega : 0 < omega) (hlambda : 0 < lambda) (d R : ℝ) :
    d*R + (d*Real.log tau)*omega - d*omega*Real.log (2*lambda/omega) =
      d*(R-omega*Real.log (2*lambda/(tau*omega))) := by
  have he : 2*lambda/(tau*omega) = (2*lambda/omega)/tau := by ring
  have hn : 2*lambda/omega ≠ 0 := (div_pos (mul_pos (by norm_num) hlambda) homega).ne'
  rw [he,Real.log_div hn htau.ne']
  ring

/-- Zero scaled height is EXACTLY the source bridge constant-term equation
for u, with waist a=tau*omega and physical conformal factor lambda. -/
theorem matchingHeightResidual_eq_zero_iff {tau omega lambda d : ℝ}
    (htau : 0 < tau) (homega : 0 < omega) (hlambda : 0 < lambda) (hd : d ≠ 0) (R : ℝ) :
    d*R + (d*Real.log tau)*omega - d*omega*Real.log (2*lambda/omega) = 0 ↔
      tau*R = (tau*omega)*Real.log (2*lambda/(tau*omega)) := by
  rw [matchingHeightResidual_factor htau homega hlambda,mul_eq_zero,
    or_iff_right hd,sub_eq_zero]
  constructor
  · intro h
    rw [h,mul_assoc]
  · intro h
    apply mul_left_cancel₀ htau.ne'
    exact h.trans (mul_assoc _ _ _)

variable {c : ℝ} {I J : Type*} [Fintype I] [Fintype J]

/-- Literal full source height equation and actual waist tau*omega_i. -/
theorem finiteDoublingFullHeightResidual_eq_zero_iff
    (hc : 0 < c) (hc1 : c < 1) {tau d : ℝ} (htau : 0 < tau) (hd : d ≠ 0)
    (A : FiniteDoublingData c I J) (i : I) (hw : 0 < A.fullWeight i) :
    finiteDoublingFullHeightResidual (d*Real.log tau) d A i = 0 ↔
      tau*finiteDoublingFullRegularPart d A i (A.fullPole i).1 =
        (tau*A.fullWeight i)*Real.log
          (2*annulusRadius c (A.fullPole i).1.1/(tau*A.fullWeight i)) :=
  matchingHeightResidual_eq_zero_iff htau hw (annulusRadius_pos hc hc1 _) hd _

/-- Literal half-bridge source height equation and actual waist tau*kappa_j. -/
theorem finiteDoublingBoundaryHeightResidual_eq_zero_iff
    (hc : 0 < c) {tau d : ℝ} (htau : 0 < tau) (hd : d ≠ 0)
    (A : FiniteDoublingData c I J) (j : J) (hw : 0 < A.boundaryWeight j) :
    finiteDoublingBoundaryHeightResidual (d*Real.log tau) d A j = 0 ↔
      tau*finiteDoublingBoundaryRegularPart d A j (boundaryCylinderPoint c (A.boundaryAngle j)) =
        (tau*A.boundaryWeight j)*Real.log (2*c/(tau*A.boundaryWeight j)) :=
  matchingHeightResidual_eq_zero_iff htau hw hc hd _


end SteklovLean.Realization.Finite


