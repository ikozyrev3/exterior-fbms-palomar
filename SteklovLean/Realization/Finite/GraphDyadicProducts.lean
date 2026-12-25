module

public import SteklovLean.Realization.Finite.GraphLpRecurrence

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.HigherCodimensionImmersionPullbackMetric
end SteklovLean.HigherCodimensionImmersionPullbackMetric

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal NNReal BigOperators
namespace SteklovLean.Realization.Finite

def graphDyadicStep (K : Set ℂ) (B C δ : ℝ) (n : ℕ) : ℝ≥0∞ :=
  (graphLpStepFactor K B ((4*C/δ)*(2 : ℝ)^n) (2^n))^(1/(2*(2 : ℝ)^n))

theorem ennreal_recurrence_finite_product (a f : ℕ → ℝ≥0∞)
    (h : ∀ n, a (n+1) ≤ f n*a n) (N : ℕ) :
    a N ≤ (∏ n ∈ Finset.range N, f n)*a 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    calc
      a (N+1) ≤ f N*a N := h N
      _ ≤ f N*((∏ n ∈ Finset.range N, f n)*a 0) := mul_le_mul_right ih _
      _ = _ := by rw [Finset.prod_range_succ]; ring

theorem dyadic_inverse_sum (N : ℕ) :
    (∑ n ∈ Finset.range N, (1 : ℝ)/(2*2^n)) = 1-1/(2 : ℝ)^N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    field_simp
    <;> ring

theorem dyadic_weighted_sum (N : ℕ) :
    (∑ n ∈ Finset.range N, (n : ℝ)/(2*2^n)) = 1-((N : ℝ)+1)/(2 : ℝ)^N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    simp only [Nat.cast_add, Nat.cast_one]
    field_simp
    <;> ring


theorem graphLpStepFactor_dyadic_bound (K : Set ℂ) (B C δ : ℝ) (n : ℕ) :
    graphLpStepFactor K B ((4*C/δ)*(2 : ℝ)^n) (2^n) ≤
      graphLpStepFactor K B (4*C/δ) 1*(16 : ℝ≥0∞)^n := by
  have hx : (1 : ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have hsq : (1 : ℝ) ≤ (2^n)^2 := by nlinarith
  have h8 : 8*((2 : ℝ)^n)^2*B^3+2 ≤ (8*B^3+2)*((2 : ℝ)^n)^2 := by nlinarith
  have hm := mul_le_mul_of_nonneg_right h8 (sq_nonneg ((4*C/δ)*(2 : ℝ)^n))
  have hp16 : (16 : ℝ)^n = ((2 : ℝ)^n)^4 := by
    rw [← pow_mul, Nat.mul_comm n 4, pow_mul]
    norm_num
  have hreal : (8*((2 : ℝ)^n)^2*B^3+2)*((4*C/δ)*(2 : ℝ)^n)^2 ≤
      ((8*B^3+2)*(4*C/δ)^2)*(16 : ℝ)^n := by
    rw [hp16]
    convert! hm using 1 <;> ring
  have he := ENNReal.ofReal_le_ofReal hreal
  rw [mul_comm ((8*B^3+2)*(4*C/δ)^2) ((16 : ℝ)^n)] at he
  rw [ENNReal.ofReal_mul (show 0 ≤ (16 : ℝ)^n from by positivity),
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 16)] at he
  convert! mul_le_mul_right he
    ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℂ) (4/3) : ℝ≥0∞)^2 * (volume K)^(1/2 : ℝ)) using 1 <;>
    simp [graphLpStepFactor, Nat.cast_pow, mul_assoc, mul_comm, mul_left_comm]


open Bundle Manifold
open scoped Manifold
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))


end SteklovLean.Realization.Finite


