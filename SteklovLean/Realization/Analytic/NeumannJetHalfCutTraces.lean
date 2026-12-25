module

public import SteklovLean.Realization.Analytic.FilledBoundaryCircleLocalTrace
public import SteklovLean.Realization.Analytic.HalfCutNeumannTraces

@[expose] public section

/-! A function that agrees near a half cut with a jet satisfying the Neumann condition has the traces of the jet. If the
jet is within `A` of a constant `K` near the cut, the value trace is `K` and the conormal trace is `0` up to a multiple of
`A + J`, where `J` bounds the scaled norm. -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Interface
local instance localInstance_03307239_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

section
variable {d R : ℝ} {α : ℝ≥0} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1)
  (E : FilledC2HolderJet (filledDoublingA d) α) (hB : ∀ θ, filledJetRobinValue 0 E θ = 0)
  (t1 : Ici (filledDoublingA d)) (ht1 : t1.val = filledDoublingA d) (θ1 : ℝ) (hR : 0 < R) (hR1 : R ≤ 1)

include hα hB ht1 hR hd0 hd in
/-- The radial derivative of a Neumann jet along a ray from a boundary centre, including the rays in the boundary. -/
theorem neumannJet_radial_hasDerivAt (θ : AddCircle (2 * Real.pi)) (hcos : 0 ≤ circleCosine (2 * Real.pi) 1 θ) :
    HasDerivAt (fun r => filledReflectedCoordinateLift hα E hB 0 0
        (filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val, θ1) θ r))
      (filledUnitCoordinateLift E 0 1 (filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val, θ1) θ R) *
        (circleCosine (2 * Real.pi) 1 θ / filledDoublingScale d t1.val) +
       filledUnitCoordinateLift E 0 2 (filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val, θ1) θ R) *
        (circleSine (2 * Real.pi) 1 θ / filledDoublingScale d t1.val)) R := by
  have hk := filledDoublingScale_pos hd0 hd t1.property
  let curve := filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val, θ1) θ
  have hp : filledDoublingA d ≤ (curve R).1 := by
    change filledDoublingA d ≤ t1.val + R * 1 * circleCosine (2 * Real.pi) 1 θ / filledDoublingScale d t1.val
    rw [mul_one]
    exact ht1.symm.le.trans (le_add_of_nonneg_right (div_nonneg (mul_nonneg hR.le hcos) hk.le))
  have hdJ := (hasFDerivAt_filledReflectedHeight hα E hB 0 (curve R)).comp_hasDerivAt R
    (filledPhysicalRadialCurve_hasDerivAt (filledDoublingScale d t1.val) (t1.val, θ1) θ R)
  have hv (i : Fin 6) : filledReflectedCoordinateLift hα E hB 0 i (curve R) = filledUnitCoordinateLift E 0 i (curve R) := by
    let t : Ici (filledDoublingA d) := ⟨(curve R).1, hp⟩
    have hr : halfLineRetraction (filledDoublingA d) (curve R).1 = t := Subtype.ext (halfLineRetraction_eq hp)
    unfold filledReflectedCoordinateLift filledUnitCoordinateLift
    rw [hr]
    exact filledNeumannReflectedCoordinates_restrict hα E hB i t _
  apply hdJ.congr_deriv
  simp only [realCoordinateDifferential, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, hv]
  rfl

include hα hB in
theorem reflectedLift_eq_of_mem (p : ℝ × ℝ) (hp : filledDoublingA d ≤ p.1) :
    filledReflectedCoordinateLift hα E hB 0 0 p = filledUnitCoordinateLift E 0 0 p := by
  let t : Ici (filledDoublingA d) := ⟨p.1, hp⟩
  have hr : halfLineRetraction (filledDoublingA d) p.1 = t := Subtype.ext (halfLineRetraction_eq hp)
  unfold filledReflectedCoordinateLift filledUnitCoordinateLift
  rw [hr]
  exact filledNeumannReflectedCoordinates_restrict hα E hB 0 t _

include hd0 hd hα hα1 ht1 hR hR1 in
set_option maxHeartbeats 1000000 in
/-- **Traces on a half cut of a function that agrees with a Neumann jet near the cut.** -/
theorem halfCutTraces_of_neumannJet {A J K : ℝ} (hA : 0 ≤ A) (hJ : 0 ≤ J)
    (hB : ∀ θ, filledJetRobinValue 0 E θ = 0) (u : ℝ × ℝ → ℝ)
    (hu : ∀ (x : NeckHalfAngle) (r : ℝ), R ≤ r → r < 2 * R →
      u (filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val, θ1) (x.val : AddCircle (2 * Real.pi)) r) =
        filledUnitCoordinateLift E 0 0
          (filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val, θ1) (x.val : AddCircle (2 * Real.pi)) r))
    (hv : ∀ s : Ici (filledDoublingA d), s.val ≤ filledDoublingA d + 3 * R → ∀ y : ℝ, |y - θ1| ≤ 3 * R →
      |values (E.val 0) (s, (y : AddCircle (2 * Real.pi))) - K| ≤ A)
    (hjet : ∀ h : ℝ, 0 < h → h ≤ R / 4 →
      ‖E - filledCylinderConstantC2Jet (filledDoublingA d) α K‖ * h ^ 2 * (2 * h) ^ (α : ℝ) ≤ J) :
    HalfCutNeumannTraces α d t1.val θ1 R u (fun _ => K) (fun _ => 0)
      ((256 * (1 + 2 * Real.exp 2) + 1) * (320 * (512 * (25 * A + 130 * J)))) := by
  have hk := filledDoublingScale_pos hd0 hd t1.property
  have hklo := le_trans (filledDoublingC_lower hd) (filledDoublingScale_lower hd0 hd t1.property)
  let VC := filledBoundaryCircleValueJet hk hklo hR.le hR1 θ1 hα hα1 E hB
  let WC := filledBoundaryCircleNormalJet hk hklo hR.le hR1 θ1 hα hα1 E hB
  let D := filledConormalMultiplierDifferenceC1Jet hd0 hd t1 hR.le hR1 hα1
  have hmain : ‖VC - circleC2ConstantJet α K‖ + ‖WC‖ ≤ 320 * (512 * (25 * A + 130 * J)) :=
    filledBoundaryCircleJets_sub_constant_norm_le hk hklo hR hR1 θ1 hα hα1 E hB hA hJ hv hjet
  have hbase : (t1.val, θ1) = (filledDoublingA d, θ1) := Prod.ext ht1 rfl
  refine ⟨halfCircleC2RestrictionCLM α (VC - circleC2ConstantJet α K),
    -halfCircleC1RestrictionCLM α (circleC1JetProduct D WC + WC),
    boundaryValue_sub_constant_mem_neumann hk hklo hR.le hR1 θ1 hα hα1 E hB K, ?_, fun x => ?_⟩
  · rw [norm_neg]
    have h1 : ‖halfCircleC2RestrictionCLM α (VC - circleC2ConstantJet α K)‖ ≤ ‖VC - circleC2ConstantJet α K‖ :=
      norm_halfCircleC2RestrictionCLM_apply_le α _
    have hdif := norm_filledConormalMultiplierDifferenceC1Jet_le hd0 hd t1 hR.le hR1 hα1
    have h2 : ‖halfCircleC1RestrictionCLM α (circleC1JetProduct D WC + WC)‖ ≤
        (256 * (1 + 2 * Real.exp 2) * R + 1) * ‖WC‖ :=
      (norm_halfCircleC1RestrictionCLM_apply_le α _).trans ((norm_add_le _ _).trans
        ((add_le_add ((norm_circleC1JetProduct_le D WC).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdif (by norm_num : (0 : ℝ) ≤ 4)) (norm_nonneg WC))) (le_refl ‖WC‖)).trans_eq
            (by ring)))
    have h3 : (256 * (1 + 2 * Real.exp 2) * R + 1) * ‖WC‖ ≤ (256 * (1 + 2 * Real.exp 2) + 1) * ‖WC‖ :=
      mul_le_mul_of_nonneg_right (by nlinarith [Real.exp_pos 2]) (norm_nonneg _)
    have h4 : ‖VC - circleC2ConstantJet α K‖ ≤ (256 * (1 + 2 * Real.exp 2) + 1) * ‖VC - circleC2ConstantJet α K‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (by nlinarith [Real.exp_pos 2])
    have h5 := mul_le_mul_of_nonneg_left hmain (by positivity : 0 ≤ 256 * (1 + 2 * Real.exp 2) + 1)
    rw [mul_add] at h5
    linarith
  · have hcos : 0 ≤ circleCosine (2 * Real.pi) 1 (x.val : AddCircle (2 * Real.pi)) := by
      rw [circleFirstCosine_real]
      exact Real.cos_nonneg_of_mem_Icc x.property
    constructor
    · have h1 := filledBoundaryCircleValueJet_restrict hk hklo hR.le hR1 θ1 hα hα1 E hB
        (x.val : AddCircle (2 * Real.pi)) hcos
      have h2 := congrArg (fun b => filledUnitCoordinateLift E 0 0
        (filledPhysicalRadialCurve (filledDoublingScale d t1.val) b (x.val : AddCircle (2 * Real.pi)) R)) hbase
      exact (hu x R le_rfl (by linarith)).trans (h2.trans (h1.symm.trans (add_sub_cancel K _).symm))
    · have hder := neumannJet_radial_hasDerivAt hd0 hd hα E hB t1 ht1 θ1 hR (x.val : AddCircle (2 * Real.pi)) hcos
      have hu' : (fun r => u (filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val, θ1)
          (x.val : AddCircle (2 * Real.pi)) r)) =ᶠ[𝓝[Ici R] R] fun r => filledReflectedCoordinateLift hα E hB 0 0
            (filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val, θ1) (x.val : AddCircle (2 * Real.pi)) r) := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith : R < 2 * R))]
          with r hr hr2
        rw [hu x r hr hr2]
        refine (reflectedLift_eq_of_mem hα E hB _ ?_).symm
        change filledDoublingA d ≤ t1.val + r * 1 * circleCosine (2 * Real.pi) 1 (x.val : AddCircle (2 * Real.pi)) /
          filledDoublingScale d t1.val
        rw [mul_one]
        exact ht1.symm.le.trans (le_add_of_nonneg_right (div_nonneg (mul_nonneg (hR.le.trans hr) hcos) hk.le))
      have hd' : derivWithin (fun r => u (filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val, θ1)
          (x.val : AddCircle (2 * Real.pi)) r)) (Ici R) R = _ :=
        (hder.hasDerivWithinAt.congr_of_eventuallyEq hu' (hu'.self_of_nhdsWithin (mem_Ici.mpr le_rfl))).derivWithin
          (uniqueDiffWithinAt_Ici R)
      have hW := filledBoundaryCircleNormalJet_restrict hk hklo hR.le hR1 θ1 hα hα1 E hB
        (x.val : AddCircle (2 * Real.pi)) hcos
      have hW2 := congrArg (fun b => (R / filledDoublingScale d t1.val) *
        (circleCosine (2 * Real.pi) 1 (x.val : AddCircle (2 * Real.pi)) * filledUnitCoordinateLift E 0 1
          (filledPhysicalRadialCurve (filledDoublingScale d t1.val) b (x.val : AddCircle (2 * Real.pi)) R) +
        circleSine (2 * Real.pi) 1 (x.val : AddCircle (2 * Real.pi)) * filledUnitCoordinateLift E 0 2
          (filledPhysicalRadialCurve (filledDoublingScale d t1.val) b (x.val : AddCircle (2 * Real.pi)) R))) hbase
      have hW3 := hW.trans hW2.symm
      have hfac : (halfCircleC1RestrictionCLM α (circleC1JetProduct D WC + WC)).val.1 x =
          (filledDoublingScale d t1.val / filledDoublingScale d (filledPhysicalRadialCurve (filledDoublingScale d t1.val)
            (t1.val, θ1) (x.val : AddCircle (2 * Real.pi)) R).1) * values WC.val.1 (x.val : AddCircle (2 * Real.pi)) := by
        change (filledDoublingScale d t1.val / filledDoublingScale d (t1.val + R * circleCosine (2 * Real.pi) 1
            (x.val : AddCircle (2 * Real.pi)) / filledDoublingScale d t1.val) - 1) *
          values WC.val.1 (x.val : AddCircle (2 * Real.pi)) + values WC.val.1 (x.val : AddCircle (2 * Real.pi)) = _
        change _ = (filledDoublingScale d t1.val / filledDoublingScale d (t1.val + R * 1 * circleCosine (2 * Real.pi) 1
            (x.val : AddCircle (2 * Real.pi)) / filledDoublingScale d t1.val)) * _
        simp only [mul_one]
        ring
      unfold filledPhysicalCutScaledConormalTrace
      rw [hd', zero_add]
      change _ = -(halfCircleC1RestrictionCLM α (circleC1JetProduct D WC + WC)).val.1 x
      rw [hfac, hW3]
      ring

end


end Steklov.Realization.Analytic
