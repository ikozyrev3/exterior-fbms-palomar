module

public import SteklovLean.Realization.Finite.ConformalSecondJet
public import SteklovLean.Realization.Finite.SourceGraphInteriorGeometry

@[expose] public section

/-! Normal contraction of a parametrized surface after the sphere chart. -/
noncomputable section
set_option autoImplicit false
open scoped ContDiff RealInnerProductSpace
namespace SteklovLean.Realization.Finite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual second derivative of a charted parametrization, paired with
its charted normal. The extra term comes from the sphere chart's second jet. -/
theorem sphereChart_parametrization_second_normal
    {f : E → ExteriorAmbient} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hx : ‖f x‖ < 1)
    (n : ExteriorAmbient) (hn : ∀ v, inner ℝ n (fderiv ℝ f x v) = 0)
    (a b : E) :
    inner ℝ (fderiv ℝ sphereChart (f x) n)
      ((fderiv ℝ (fderiv ℝ (sphereChart ∘ f)) x a) b) =
      sphereChartEuclideanScale (f x) *
        (inner ℝ n ((fderiv ℝ (fderiv ℝ f) x a) b) -
          inner ℝ (fderiv ℝ f x a) (fderiv ℝ f x b) *
            inner ℝ (-(sphereChartDenom (f x))⁻¹ •
              (-sphereChartXAxis + (1/2 : ℝ) • f x)) n) := by
  have hd := (sphereChartDenom_pos_of_norm_lt_one (f x) hx).ne'
  have hs : ContDiffAt ℝ 2 sphereChart (f x) :=
    (sphereChart_contDiffAt_of_denom_ne (f x) hd).of_le (by simp)
  have he := secondDerivative_comp_at hs hf b a
  rw [secondDerivative_slice_eq_at (hs.comp x hf),
    secondDerivative_slice_eq_at hf] at he
  rw [he, inner_add_right, sphereChart_fderiv_inner (f x) n _ hd,
    sphereChart_secondJet_eq (f x) _ _ hx,
    sphereChart_fderiv_inner (f x) n _ hd]
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right, hn, mul_zero,
    zero_add, zero_sub]
  simp only [sphereChartEuclideanScale]
  rw [real_inner_comm (fderiv ℝ f x b) (fderiv ℝ f x a)]
  rw [real_inner_comm n (-(sphereChartDenom (f x))⁻¹ •
    (-sphereChartXAxis + (1/2 : ℝ) • f x))]
  simp only [real_inner_smul_right, inner_add_right, inner_neg_right, inner_neg_right]
  ring

end SteklovLean.Realization.Finite


