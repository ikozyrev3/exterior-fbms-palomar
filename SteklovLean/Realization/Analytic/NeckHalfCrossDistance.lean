module

public import SteklovLean.Realization.Analytic.NeckHalfNeumannC2

@[expose] public section

/-! Exact distances between opposite reflected half circles and their common endpoints. -/
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Set

theorem halfCircle_cross_distance (x y : NeckHalfAngle) :
    dist (x.val : AddCircle (2*Real.pi)) ((Real.pi : AddCircle (2*Real.pi))-(y.val : AddCircle (2*Real.pi))) =
      Real.pi-|x.val+y.val| := by
  rw [dist_eq_norm]
  have he : (x.val : AddCircle (2*Real.pi))-((Real.pi : AddCircle (2*Real.pi))-(y.val : AddCircle (2*Real.pi))) =
      ((x.val+y.val-Real.pi : ℝ) : AddCircle (2*Real.pi)) := by
    rw [AddCircle.coe_sub,AddCircle.coe_add]
    abel
  rw [he]
  by_cases h : 0 ≤ x.val+y.val
  · have ht : |x.val+y.val-Real.pi| ≤ |2*Real.pi|/2 := by
      rw [abs_le,abs_of_pos (by positivity : 0 < 2*Real.pi)]
      constructor <;> linarith [x.property.1,x.property.2,y.property.1,y.property.2]
    rw [(AddCircle.norm_coe_eq_abs_iff (2*Real.pi) (by positivity)).mpr ht,
      abs_of_nonpos (by linarith [x.property.2,y.property.2]),abs_of_nonneg h]
    ring
  · have he' : ((x.val+y.val-Real.pi : ℝ) : AddCircle (2*Real.pi)) =
        ((x.val+y.val+Real.pi : ℝ) : AddCircle (2*Real.pi)) := by
      have hc := AddCircle.coe_add_period (2*Real.pi) (x.val+y.val-Real.pi)
      convert hc.symm using 1 <;> congr 1 <;> ring
    have ht : |x.val+y.val+Real.pi| ≤ |2*Real.pi|/2 := by
      rw [abs_le,abs_of_pos (by positivity : 0 < 2*Real.pi)]
      constructor <;> linarith [x.property.1,x.property.2,y.property.1,y.property.2]
    rw [he',(AddCircle.norm_coe_eq_abs_iff (2*Real.pi) (by positivity)).mpr ht,
      abs_of_nonneg (by linarith [x.property.1,y.property.1]),abs_of_neg (lt_of_not_ge h)]
    ring

theorem exists_half_common_endpoint_distance_le (x y : NeckHalfAngle) :
    ∃ right : Bool,
      dist x (halfAngleEndpoint right) ≤ dist (x.val : AddCircle (2*Real.pi))
        ((Real.pi : AddCircle (2*Real.pi))-(y.val : AddCircle (2*Real.pi))) ∧
      dist y (halfAngleEndpoint right) ≤ dist (x.val : AddCircle (2*Real.pi))
        ((Real.pi : AddCircle (2*Real.pi))-(y.val : AddCircle (2*Real.pi))) := by
  rw [halfCircle_cross_distance]
  by_cases h : 0 ≤ x.val+y.val
  · refine ⟨true,?_,?_⟩
    · change |x.val-Real.pi/2| ≤ _
      rw [abs_of_nonpos (by linarith [x.property.2]),abs_of_nonneg h]
      linarith [y.property.2]
    · change |y.val-Real.pi/2| ≤ _
      rw [abs_of_nonpos (by linarith [y.property.2]),abs_of_nonneg h]
      linarith [x.property.2]
  · refine ⟨false,?_,?_⟩
    · change |x.val-(-(Real.pi/2))| ≤ _
      rw [abs_of_nonneg (by linarith [x.property.1]),abs_of_neg (lt_of_not_ge h)]
      linarith [y.property.1]
    · change |y.val-(-(Real.pi/2))| ≤ _
      rw [abs_of_nonneg (by linarith [y.property.1]),abs_of_neg (lt_of_not_ge h)]
      linarith [x.property.1]

theorem halfCircle_reflection_dist (θ φ : AddCircle (2*Real.pi)) :
    dist ((Real.pi : AddCircle (2*Real.pi))-θ) ((Real.pi : AddCircle (2*Real.pi))-φ) = dist θ φ := by
  rw [dist_eq_norm,show (Real.pi : AddCircle (2*Real.pi))-θ-((Real.pi : AddCircle (2*Real.pi))-φ) = -(θ-φ) by abel,norm_neg]
  simpa using! (dist_eq_norm θ φ).symm

end Steklov.Realization.Analytic.Neck
