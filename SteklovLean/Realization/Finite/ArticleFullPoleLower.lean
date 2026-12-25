module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import SteklovLean.Realization.Finite.ArticleRelativeField

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite.ForceBallField
end SteklovLean.Realization.Finite.ForceBallField

@[expose] public section

/-! Only the direct logarithm is singular near a high interior pole. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField
open FraserSargentProperEmbedding (HalfCylinder)

variable {c ε s t : ℝ}

theorem high_pole_modes_lower (hc : 1/2 ≤ c) (hc1 : c < 1)
    (hs : Real.artanh c + 1/2 ≤ s) (ht : Real.artanh c ≤ t)
    (he : 0 < ε) (he1 : ε ≤ 1) (θ : Real.Angle) (hsep : ε ≤ |t-s| + angleChord θ) :
    -(|Real.log ε| + 2*modeConstant) ≤ greenAngleNonzeroSum c t s θ := by
  have hs' : Real.artanh c ≤ s := by linarith
  have hreg : t ≠ s ∨ (θ.toReal : Real.Angle) ≠ 0 := by
    rw [Real.Angle.coe_toReal]
    by_contra! h
    rw [h.1,h.2,angleChord_zero,sub_self,abs_zero,add_zero] at hsep
    exact he.not_ge hsep
  have de := greenAngleNonzeroSum_coe_log_decomposition (by linarith : 0 < c) hc1 ht hs' hreg
  rw [Real.Angle.coe_toReal] at de
  rw [de]
  change _ ≤ dampedLogKernel |t-s| θ.toReal +
    dampedLogKernel (t+s-2*Real.artanh c) θ.toReal + 2*greenPositiveRemainderSum c t s θ.toReal
  have hr := greenPositiveRemainderSum_uniform_bound_of_half_le hc hc1 hs' t θ.toReal ht
  have h2 := dampedLogKernel_small_gap_bound (ε := 1) one_pos le_rfl
    (by linarith : 1/2 ≤ t+s-2*Real.artanh c) θ.toReal
  rw [Real.log_one,abs_zero] at h2
  have h1 : |dampedLogKernel |t-s| θ.toReal| ≤ |Real.log ε| + Real.log 4 + |Real.log 2| := by
    by_cases h : ε/2 ≤ |t-s|
    · exact dampedLogKernel_small_gap_bound he he1 h _
    have ha : ε/2 ≤ angleChord (θ.toReal : Real.Angle) := by
      rw [Real.Angle.coe_toReal]
      linarith
    have hl := dampedLogKernel_angular_bound (half_pos he) (abs_nonneg (t-s)) θ.toReal ha
    rw [show ε/2/2 = ε/4 by ring,Real.log_div he.ne' (by norm_num : (4:ℝ) ≠ 0)] at hl
    have hb := abs_sub (Real.log ε) (Real.log 4)
    rw [abs_of_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4))] at hb
    linarith
  unfold modeConstant
  linarith only [(abs_le.mp h1).1,(abs_le.mp h2).1,(abs_le.mp hr).1]

def zeroGrowth (s t : ℝ) := max (t-s) 0 * radialW t * radialW s

theorem high_pole_lower (hc : 1/2 ≤ c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (p : InteriorCylinderPole c) (hs : Real.artanh c + 1/2 ≤ (p.val.1 : ℝ))
    (q : HalfCylinder (Real.artanh c)) (he : 0 < ε) (he1 : ε ≤ 1)
    (hsep : ε ≤ cylinderPoleChordSeparation p.val q) :
    zeroGrowth p.val.1 q.1 - (|Real.log ε| + 2*modeConstant) ≤
      interiorCylinderPoleFieldExtension c p q := by
  have ne : q ≠ p.val :=
    mt (cylinderPoleChordSeparation_eq_zero_iff _ _).mpr (he.trans_le hsep).ne'
  have h := high_pole_modes_lower hc hc1 hs q.1.property he he1
    (q.2 - p.val.2) hsep
  unfold interiorCylinderPoleFieldExtension zeroGrowth
  rw [dite_eq_right ne]
  rcases le_total (q.1 : ℝ) p.val.1 with ht|ht
  · rw [interiorCylinderPoleField_below_eq_nonzero_modes c p _ ht,
      max_eq_right (sub_nonpos.mpr ht),zero_mul,zero_mul,zero_sub]
    exact h
  rw [interiorCylinderPoleField_above_eq_zero_plus_modes hd p _ ht,
    max_eq_left (sub_nonneg.mpr ht)]
  dsimp only
  linarith only [h,radialW_strictMono.monotone ht]

end SteklovLean.Realization.Finite.BridgeScale
