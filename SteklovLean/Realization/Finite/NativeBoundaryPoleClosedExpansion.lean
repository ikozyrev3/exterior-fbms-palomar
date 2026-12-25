module

public import SteklovLean.Realization.Finite.NativeBoundaryPoleExpansion

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)

/-- Exact decomposition of the actual boundary pole on the closed physical
half-cylinder, including both boundary rays away from the pole. -/
theorem boundaryCylinderPolePullback_log_smooth_decomposition_closed {c h φ : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (v : AddCircle (2*Real.pi))
    (hh : 0 ≤ h) (hφ : |φ| ≤ Real.pi)
    (hne : h ≠ 0 ∨ (φ : Real.Angle) ≠ 0) :
    boundaryCylinderPolePullback c v (Real.artanh c+h) φ =
      Real.log (Real.sqrt (h^2+φ^2)) +
        (radialW (Real.artanh c+h)/(2*criticality c) - h/2 +
         greenPositiveRemainderSum c (Real.artanh c+h) (Real.artanh c) φ +
         smoothLogarithmicPoleCorrection (h,φ)) := by
  rcases hh.eq_or_lt with h0 | hp
  · subst h
    have hangle : (φ : Real.Angle) ≠ 0 := by simpa using hne
    let p := boundaryCylinderPoint c v
    let q : HalfCylinder (Real.artanh c) :=
      (⟨Real.artanh c,show Real.artanh c ≤ Real.artanh c from le_rfl⟩,v+(φ : AddCircle (2*Real.pi)))
    have hq : q ≠ p := by
      intro he
      have hh := congrArg Prod.snd he
      apply hangle
      exact add_left_cancel (show v+(φ : AddCircle (2*Real.pi)) = v+0 by simpa [p,q,boundaryCylinderPoint] using hh)
    have hsum := greenAngleNonzeroSum_coe_log_decomposition hc hc1
      (t := Real.artanh c) (s := Real.artanh c) le_rfl le_rfl (Or.inr hangle)
    have hfield := (boundaryCylinderPoleField_modes_hasSum hc hc1 v ⟨q,hq⟩).tsum_eq
    have hcoord : ((0,φ) : ℝ × ℝ) ≠ (0,0) := by
      intro he
      have hφ0 : φ = 0 := congrArg Prod.snd he
      exact hangle (by simp [hφ0])
    have hl := dampedLogKernel_sub_log_radius_eq_logarithmicPoleCorrection hcoord hφ
    have hs := logarithmicPoleCorrection_add_half_abs_eq_smooth_physical_strip (0,φ) hφ
    have hangleeq : ((q.2 : Real.Angle)-v) = (φ : Real.Angle) := by dsimp [q]; abel
    have he : boundaryCylinderPolePullback c v (Real.artanh c) φ = boundaryCylinderPoleField c v ⟨q,hq⟩ := by
      unfold boundaryCylinderPolePullback
      rw [dite_eq_left le_rfl,boundaryCylinderPoleFieldExtension,dite_eq_right hq]
    simp only [add_zero,zero_pow,OfNat.ofNat_ne_zero,zero_add,zero_div,sub_zero]
    rw [he,boundaryCylinderPoleField, hfield]
    change radialW (Real.artanh c)/(2*criticality c) - (-1/2:ℝ)*
      greenAngleNonzeroSum c (Real.artanh c) (Real.artanh c) ((q.2 : Real.Angle)-v) = _
    rw [show Real.artanh c+Real.artanh c-2*Real.artanh c = 0 by ring] at hsum
    rw [hangleeq,hsum]
    simp only [sub_self,abs_zero,mul_zero,zero_add,zero_div] at *
    unfold greenPositiveRemainderSum at *
    linear_combination hl + hs
  · exact boundaryCylinderPolePullback_log_smooth_decomposition hc hc1 v hp hφ


end SteklovLean.Realization.Finite


