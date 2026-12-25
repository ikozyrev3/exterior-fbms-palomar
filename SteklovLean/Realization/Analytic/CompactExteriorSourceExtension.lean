module

public import SteklovLean.Realization.Analytic.Holder.SourceProduct
public import SteklovLean.Realization.Analytic.HoleCompactCutoffSource

@[expose] public section

/-! Compact extensions of Sources on possibly unbounded subsets, when
the source itself is zero outside the physical cutoff ball. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set

theorem exists_compact_exterior_source_extension {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (D : Set ℂ)
    (f : Source D α) (hf : ∀ z : D, 2≤‖z.val‖ → values f z=0) :
    ∃ q : Source ℂ α,
      (∀ z : D, values q z.val=values f z) ∧
      (∀ z : ℂ, 4≤‖z‖ → values q z=0) ∧
      HasCompactSupport (fun z : ℂ => values q z) ∧
      ‖q‖≤4*max 2 (filledRadialCutoffBound 1)*‖f‖ := by
  obtain ⟨g,he,hv,hg⟩ := exists_subset_source_extension hα hα1 D f
  have hgn : ‖g‖≤‖f‖ := by
    rw [norm_source_eq,norm_source_eq]
    exact max_le_max hv hg
  let χ := holeCompactCutoffSource (by norm_num : (0:ℝ)<1) hα1
  have hχ : ‖χ‖≤2*max 2 (filledRadialCutoffBound 1) := by
    have h := holeCompactCutoffSource_scaled_norm_le (by norm_num : (0:ℝ)<1) hα1
    rw [sourceScaledHolderNorm_eq,Real.one_rpow,one_mul] at h
    exact (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)).trans h
  let q := sourceProduct χ g
  have hz : ∀ z : ℂ, 4≤‖z‖ → values q z=0 := by
    intro z hz
    change values χ z*values g z=0
    rw [holeCompactCutoffSource_zero (by norm_num : (0:ℝ)<1) hα1 (by simpa using hz),zero_mul]
  refine ⟨q,?_,hz,?_,?_⟩
  · intro z
    change values χ z.val*values g z.val=values f z
    by_cases hz : ‖z.val‖≤2
    · rw [holeCompactCutoffSource_one (by norm_num : (0:ℝ)<1) hα1 (by simpa using hz),one_mul]
      exact he z
    · rw [he z,hf z (le_of_not_ge hz),mul_zero]
  · apply HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 4)
    intro z hzout
    apply hz z
    exact le_of_lt (by simpa [Metric.mem_closedBall,dist_zero_right] using hzout)
  · have hb := mul_le_mul hχ hgn (norm_nonneg g) (by positivity : 0≤2*max 2 (filledRadialCutoffBound 1))
    have halg (a b : ℝ) : 2*(2*a*b)=4*a*b := by ring
    apply (norm_sourceProduct_le χ g).trans
    simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ)≤2)).trans_eq (halg _ _)

end Steklov.Realization.Analytic
