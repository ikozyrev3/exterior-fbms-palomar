module

public import SteklovLean.Realization.Finite.LogarithmicGraphEnds

@[expose] public section

/-! Uniform sublinear control for regular graph heights, including paths
whose projection does not escape. This is needed for nonparallel graph
intersection; no intersection conclusion is assumed here. -/
noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite

theorem log_le_small_linear_add (r δ : ℝ) (hr : 0 < r) (hδ : 0 < δ) :
    Real.log r ≤ δ * r + |Real.log δ| := by
  have h := Real.log_le_sub_one_of_pos (mul_pos hδ hr)
  rw [Real.log_mul hδ.ne' hr.ne'] at h
  linarith [neg_le_abs (Real.log δ)]

variable {E : Type*} [SeminormedAddCommGroup E] {f : E → ℝ} {μ ζ : ℝ}

/-- ONE exterior radius works for ALL requested small linear coefficients.
The additive constant may depend on that coefficient, never on the point. -/
theorem LogarithmicHeightExpansion.uniform_sublinear_bound
    (h : LogarithmicHeightExpansion f μ ζ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 ≤ B ∧
      ∀ x : E, R ≤ ‖x‖ → |f x| ≤ ε * ‖x‖ + B := by
  obtain ⟨C, R, hC, hR, hb⟩ := h
  refine ⟨R, hR, ?_⟩
  intro ε hε
  let δ := ε / (|μ| + 1)
  have hm : 0 < |μ| + 1 := by positivity
  have hδ : 0 < δ := div_pos hε hm
  have hδμ : |μ| * δ ≤ ε := by
    dsimp [δ]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hm).mpr
    nlinarith [abs_nonneg μ]
  refine ⟨|μ| * |Real.log δ| + |ζ| + C, by positivity, ?_⟩
  intro x hx
  have hr : 1 ≤ ‖x‖ := hR.trans hx
  have hr0 : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hr
  have hlog := log_le_small_linear_add ‖x‖ δ hr0 hδ
  have hdiv : C / ‖x‖ ≤ C := (div_le_self hC hr)
  have hbase : |f x| ≤ |μ| * Real.log ‖x‖ + |ζ| + C := by
    have he : f x = (μ * Real.log ‖x‖ + ζ) + logarithmicHeightRemainder f μ ζ x := by
      dsimp [logarithmicHeightRemainder]
      ring
    calc
      |f x| = |(μ * Real.log ‖x‖ + ζ) + logarithmicHeightRemainder f μ ζ x| := congrArg abs he
      _ ≤ |μ * Real.log ‖x‖ + ζ| + |logarithmicHeightRemainder f μ ζ x| := abs_add_le _ _
      _ ≤ (|μ * Real.log ‖x‖| + |ζ|) + C / ‖x‖ := add_le_add (abs_add_le _ _) (hb x hx)
      _ ≤ |μ| * Real.log ‖x‖ + |ζ| + C := by
        rw [abs_mul, abs_of_nonneg (Real.log_nonneg hr)]
        linarith
  have hlogmul := mul_le_mul_of_nonneg_left hlog (abs_nonneg μ)
  have hsmall := mul_le_mul_of_nonneg_right hδμ (norm_nonneg x)
  nlinarith


end SteklovLean.Realization.Finite


