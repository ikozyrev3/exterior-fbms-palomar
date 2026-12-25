module

public import SteklovLean.Realization.Analytic.Holder.CirclePoissonHalfCylinder
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonSemigroup

@[expose] public section

/-! # Actual height translation and contraction on the closed half-cylinder -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open Set
local instance localInstance_adcb50fd_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem logarithmicPoissonFamily_semigroup (F : C(AddCircle (2 * Real.pi), ℝ))
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    circlePoissonFamily (Real.exp (-s)) (circlePoissonFamily (Real.exp (-t)) F) =
      circlePoissonFamily (Real.exp (-(s+t))) F := by
  rw [circlePoissonFamily_semigroup (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs))
    (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))]
  rw [neg_add, Real.exp_add]

theorem halfCylinderPoisson_semigroup (F : C(AddCircle (2 * Real.pi), ℝ))
    (s t : Ici (0 : ℝ)) :
    (halfCylinderPoisson ((halfCylinderPoisson F).curry t)).curry s =
      (halfCylinderPoisson F).curry ⟨s.val+t.val, by exact add_nonneg (show (0 : ℝ) ≤ s.val from s.property) (show (0 : ℝ) ≤ t.val from t.property)⟩ := by
  change circlePoissonFamily (Real.exp (-s.val)) (circlePoissonFamily (Real.exp (-t.val)) F) = _
  exact logarithmicPoissonFamily_semigroup F s.property t.property

/-- Height translation is contractive on differences of arbitrary continuous
boundary data, including the boundary height zero. -/
theorem norm_halfCylinderPoisson_sub_le (F G : C(AddCircle (2 * Real.pi), ℝ))
    (t : Ici (0 : ℝ)) :
    ‖(halfCylinderPoisson F).curry t - (halfCylinderPoisson G).curry t‖ ≤ ‖F-G‖ := by
  change ‖circlePoissonFamily (Real.exp (-t.val)) F - circlePoissonFamily (Real.exp (-t.val)) G‖ ≤ _
  rw [← map_sub]
  exact norm_circlePoissonFamily_apply_le _ _

/-- Every height increment is controlled by the actual boundary error at
that increment; no differentiability of the boundary data is required. -/
theorem norm_halfCylinderPoisson_height_increment_le
    (F : C(AddCircle (2 * Real.pi), ℝ)) (s t : Ici (0 : ℝ)) :
    ‖(halfCylinderPoisson F).curry ⟨s.val+t.val, by exact add_nonneg (show (0 : ℝ) ≤ s.val from s.property) (show (0 : ℝ) ≤ t.val from t.property)⟩ -
      (halfCylinderPoisson F).curry s‖ ≤ ‖(halfCylinderPoisson F).curry t - F‖ := by
  rw [← halfCylinderPoisson_semigroup F s t]
  exact norm_halfCylinderPoisson_sub_le _ F s

theorem norm_halfCylinderPoisson_height_difference_le
    (F : C(AddCircle (2 * Real.pi), ℝ)) (s t : Ici (0 : ℝ)) (hst : s.val ≤ t.val) :
    ‖(halfCylinderPoisson F).curry t - (halfCylinderPoisson F).curry s‖ ≤
      ‖(halfCylinderPoisson F).curry ⟨t.val-s.val, sub_nonneg.mpr hst⟩ - F‖ := by
  have h := norm_halfCylinderPoisson_height_increment_le F s ⟨t.val-s.val, sub_nonneg.mpr hst⟩
  have he : (⟨s.val+(t.val-s.val), add_nonneg s.property (sub_nonneg.mpr hst)⟩ : Ici (0 : ℝ)) = t :=
    Subtype.ext (by simp)
  simpa only [he] using! h

/-- Symmetric version: the height separation alone determines the
boundary error which bounds the actual continuous-circle difference. -/
theorem norm_halfCylinderPoisson_height_separation_le
    (F : C(AddCircle (2 * Real.pi), ℝ)) (s t : Ici (0 : ℝ)) :
    ‖(halfCylinderPoisson F).curry t - (halfCylinderPoisson F).curry s‖ ≤
      ‖(halfCylinderPoisson F).curry ⟨|t.val-s.val|, by exact abs_nonneg (t.val-s.val)⟩ - F‖ := by
  by_cases hst : s.val ≤ t.val
  · simpa only [abs_of_nonneg (sub_nonneg.mpr hst)] using!
      norm_halfCylinderPoisson_height_difference_le F s t hst
  · have hts := le_of_not_ge hst
    rw [norm_sub_rev]
    have h := norm_halfCylinderPoisson_height_difference_le F t s hts
    have he : |t.val-s.val| = s.val-t.val := abs_of_nonpos (sub_nonpos.mpr hts) |>.trans (by ring)
    simpa only [he] using! h

end Steklov.Realization.Analytic.Holder
