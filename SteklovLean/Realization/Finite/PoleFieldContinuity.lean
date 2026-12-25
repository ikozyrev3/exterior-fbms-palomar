module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import SteklovLean.Realization.Finite.BoundaryPolePullback

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 40000

/-- A local angular lift based at the EVALUATION point, valid even when the
source-relative canonical representative is on its branch cut. -/
def nativePoleAngleLift {T : ℝ} (p q0 q : HalfCylinder T) : ℝ :=
  Real.Angle.toReal (q.2-q0.2) + Real.Angle.toReal (q0.2-p.2)

theorem nativePoleAngleLift_coe {T : ℝ} (p q0 q : HalfCylinder T) :
    (nativePoleAngleLift p q0 q : Real.Angle) = q.2-p.2 := by
  unfold nativePoleAngleLift
  rw [Real.Angle.coe_add,Real.Angle.coe_toReal,Real.Angle.coe_toReal]
  abel

theorem nativePoleAngleLift_continuousAt {T : ℝ} (p q0 : HalfCylinder T) :
    ContinuousAt (nativePoleAngleLift p q0) q0 := by
  have hinner : ContinuousAt (fun q : HalfCylinder T => (q.2 : Real.Angle)-(q0.2 : Real.Angle)) q0 := by fun_prop
  have houter : ContinuousAt Real.Angle.toReal ((q0.2 : Real.Angle)-(q0.2 : Real.Angle)) := by
    simpa only [sub_self] using angle_toReal_continuousAt_zero
  exact (houter.comp (f := fun q : HalfCylinder T => (q.2 : Real.Angle)-(q0.2 : Real.Angle)) hinner).add_const _

/-- Log continuity at ALL nonsingular damped phases, including zero damping
at a nonzero native angle. -/
theorem dampedLogKernel_continuousAt_regular {h phi : ℝ} (hh : 0 ≤ h)
    (hne : h ≠ 0 ∨ (phi : Real.Angle) ≠ 0) :
    ContinuousAt (fun z : ℝ × ℝ => dampedLogKernel z.1 z.2) (h,phi) := by
  have hz : (1 : ℂ) - (Real.exp (-h) : ℂ)*Complex.exp ((phi : ℂ)*Complex.I) ≠ 0 := by
    by_cases hh0 : h = 0
    · have hp : (phi : Real.Angle) ≠ 0 := hne.resolve_left (not_not.mpr hh0)
      rw [hh0,neg_zero,Real.exp_zero,Complex.ofReal_one,one_mul]
      exact sub_ne_zero.mpr (angle_coe_ne_zero_implies_phase_ne_one hp).symm
    · exact dampedLogKernel_argument_ne_zero (lt_of_le_of_ne hh (Ne.symm hh0)) phi
  have hC : Continuous (fun z : ℝ × ℝ => (1 : ℂ) -
    (Real.exp (-z.1) : ℂ)*Complex.exp ((z.2 : ℂ)*Complex.I)) := by fun_prop
  have hlog : ContinuousAt Real.log ‖(1 : ℂ) - (Real.exp (-h) : ℂ)*Complex.exp ((phi : ℂ)*Complex.I)‖ :=
    Real.continuousAt_log (norm_ne_zero_iff.mpr hz)
  exact hlog.comp (x := (h,phi)) (f := fun z : ℝ × ℝ => ‖(1 : ℂ) -
    (Real.exp (-z.1) : ℂ)*Complex.exp ((z.2 : ℂ)*Complex.I)‖) hC.norm.continuousAt

/-- Continuity of the ORIGINAL conditional nonzero-mode sum on the native
closed half-cylinder away from its pole, with no branch-cut exclusion. -/
theorem greenAngleNonzeroSum_native_continuousAt {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (p q0 : HalfCylinder (Real.artanh c)) (hne : q0 ≠ p) :
    ContinuousAt (fun q : HalfCylinder (Real.artanh c) =>
      greenAngleNonzeroSum c q.1 p.1 (q.2-p.2)) q0 := by
  let phi := nativePoleAngleLift p q0
  have hphi : ContinuousAt phi q0 := nativePoleAngleLift_continuousAt p q0
  have ht : Continuous (fun q : HalfCylinder (Real.artanh c) => (q.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
  have hphase : (phi q0 : Real.Angle) = q0.2-p.2 := nativePoleAngleLift_coe p q0 q0
  have hsep := halfCylinder_ne_pole_separation p q0 hne
  have hd : |(q0.1 : ℝ)-(p.1 : ℝ)| ≠ 0 ∨ (phi q0 : Real.Angle) ≠ 0 := by
    rw [hphase]
    exact hsep.imp_left (fun h => abs_ne_zero.mpr (sub_ne_zero.mpr h))
  have hD := (dampedLogKernel_continuousAt_regular (abs_nonneg _) hd).comp
    (f := fun q : HalfCylinder (Real.artanh c) => (|(q.1 : ℝ)-(p.1 : ℝ)|,phi q))
    (by fun_prop)
  have hRpos : 0 ≤ (q0.1 : ℝ)+(p.1 : ℝ)-2*Real.artanh c := by
    have ht0 : Real.artanh c ≤ (q0.1 : ℝ) := q0.1.2
    have hp0 : Real.artanh c ≤ (p.1 : ℝ) := p.1.2
    linarith
  have hRsep : (q0.1 : ℝ)+(p.1 : ℝ)-2*Real.artanh c ≠ 0 ∨ (phi q0 : Real.Angle) ≠ 0 := by
    by_cases hp : (phi q0 : Real.Angle) ≠ 0
    · exact Or.inr hp
    · left
      have hs := hd.resolve_right hp
      intro he
      have ht0 : Real.artanh c ≤ (q0.1 : ℝ) := q0.1.2
      have hp0 : Real.artanh c ≤ (p.1 : ℝ) := p.1.2
      apply hs
      have hts : (q0.1 : ℝ) = (p.1 : ℝ) := by linarith
      rw [hts,sub_self,abs_zero]
  have hR := (dampedLogKernel_continuousAt_regular hRpos hRsep).comp
    (f := fun q : HalfCylinder (Real.artanh c) => ((q.1 : ℝ)+(p.1 : ℝ)-2*Real.artanh c,phi q))
    (by fun_prop)
  have hrem : ContinuousAt (fun q : HalfCylinder (Real.artanh c) => greenPositiveRemainderSum c q.1 p.1 (phi q)) q0 := by
    have hOn := greenPositiveRemainderSum_continuousOn hc hc1 p.1.2
      ((q0.1 : ℝ),phi q0) q0.1.2
    have hmap : ContinuousAt (fun q : HalfCylinder (Real.artanh c) => ((q.1 : ℝ),phi q)) q0 := by fun_prop
    exact (hOn.comp (f := fun q : HalfCylinder (Real.artanh c) => ((q.1 : ℝ),phi q)) (s := univ) hmap.continuousWithinAt
      (fun q _ => q.1.2)).continuousAt univ_mem
  have hloc : (fun q : HalfCylinder (Real.artanh c) => greenAngleNonzeroSum c q.1 p.1 (q.2-p.2)) =ᶠ[𝓝 q0]
      (fun q => dampedLogKernel |(q.1 : ℝ)-(p.1 : ℝ)| (phi q) +
        dampedLogKernel ((q.1 : ℝ)+(p.1 : ℝ)-2*Real.artanh c) (phi q) +
          2*greenPositiveRemainderSum c q.1 p.1 (phi q)) := by
    filter_upwards [(isOpen_ne_fun continuous_id continuous_const).mem_nhds hne] with q hq
    have he := greenAngleNonzeroSum_coe_log_decomposition hc hc1 q.1.2 p.1.2
      (φ := phi q) (by rw [nativePoleAngleLift_coe]; exact halfCylinder_ne_pole_separation p q hq)
    rw [nativePoleAngleLift_coe] at he
    exact he
  exact ((hD.add hR).add (hrem.const_mul 2)).congr_of_eventuallyEq hloc

set_option backward.isDefEq.respectTransparency true

/-- The ORIGINAL I extension is continuous at EVERY native point other than
its pole, including the boundary and the source-relative angular cut. -/
theorem interiorCylinderPoleFieldExtension_continuousAt {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (p : InteriorCylinderPole c)
    (q0 : HalfCylinder (Real.artanh c)) (hne : q0 ≠ p.1) :
    ContinuousAt (interiorCylinderPoleFieldExtension c p) q0 := by
  have ht : Continuous (fun q : HalfCylinder (Real.artanh c) => (q.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
  have hzero : Continuous (fun q : HalfCylinder (Real.artanh c) =>
      robinGreenCoefficient c 0 q.1 p.1.1 - radialW p.1.1 * upsilon c q.1 / criticality c) :=
    ((robinGreenCoefficient_continuous_section c 0 p.1.1).comp ht).sub
      ((continuous_const.mul ((upsilon_contDiff c).continuous.comp ht)).div_const _)
  have he : interiorCylinderPoleFieldExtension c p =ᶠ[𝓝 q0]
      (fun q => robinGreenCoefficient c 0 q.1 p.1.1 - radialW p.1.1 * upsilon c q.1 / criticality c +
        greenAngleNonzeroSum c q.1 p.1.1 (q.2-p.1.2)) := by
    filter_upwards [(isOpen_ne_fun continuous_id continuous_const).mem_nhds hne] with q hq
    change q ≠ p.1 at hq
    rw [interiorCylinderPoleFieldExtension,dite_eq_right hq]
    rfl
  exact (hzero.continuousAt.add (greenAngleNonzeroSum_native_continuousAt hc hc1 p.1 q0 hne)).congr_of_eventuallyEq he

/-- The ORIGINAL P extension is continuous at EVERY native point other than
its boundary pole, without an artificial angular cut or radial exclusion. -/
theorem boundaryCylinderPoleFieldExtension_continuousAt {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (v : AddCircle (2*Real.pi))
    (q0 : HalfCylinder (Real.artanh c)) (hne : q0 ≠ boundaryCylinderPoint c v) :
    ContinuousAt (boundaryCylinderPoleFieldExtension c v) q0 := by
  have ht : Continuous (fun q : HalfCylinder (Real.artanh c) => (q.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
  have hz : Continuous (fun q : HalfCylinder (Real.artanh c) => radialW q.1/(2*criticality c)) :=
    ((radialW_contDiff).continuous.comp ht).div_const _
  have he : boundaryCylinderPoleFieldExtension c v =ᶠ[𝓝 q0]
      (fun q => radialW q.1/(2*criticality c) - (-1/2 : ℝ)*
        greenAngleNonzeroSum c q.1 (Real.artanh c) (q.2-v)) := by
    filter_upwards [(isOpen_ne_fun continuous_id continuous_const).mem_nhds hne] with q hq
    change q ≠ boundaryCylinderPoint c v at hq
    rw [boundaryCylinderPoleFieldExtension,dite_eq_right hq,boundaryCylinderPoleField,
      (boundaryCylinderPoleField_modes_hasSum hc hc1 v ⟨q,hq⟩).tsum_eq]
  exact (hz.continuousAt.sub
    ((greenAngleNonzeroSum_native_continuousAt hc hc1 (boundaryCylinderPoint c v) q0 hne).const_mul (-1/2))).congr_of_eventuallyEq he


end SteklovLean.Realization.Finite


