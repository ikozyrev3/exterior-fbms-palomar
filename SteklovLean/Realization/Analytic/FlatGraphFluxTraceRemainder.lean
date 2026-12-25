module

public import Mathlib.Analysis.Fourier.AddCircle
public import SteklovLean.Realization.Analytic.FlatGraphFluxCentralDifference

@[expose] public section

/-! Quantitative full-centre flux error from the article's local gradient
expansion, with the base gradient still fixed to zero. -/
noncomputable section
open MeasureTheory
namespace Steklov.Realization.Analytic

local instance localInstance_29e68b87_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The tangent plane used for a full-centre cut. -/
abbrev FullCentrePlane := EuclideanSpace ℝ (Fin 2)


/-- The quadratic central-difference coefficient of a vector-valued cut jet. -/
def fullCentreVectorQuadraticFlux (p k n : FullCentrePlane) : ℝ :=
  fullCentreGraphFluxQuadraticTerm (‖p‖^2) (inner ℝ k n)
    (inner ℝ p k) (inner ℝ p n)

/-- The exact full-centre current central difference of a cut jet. -/
def fullCentreVectorCurrentCentralDifference
    (p k n : FullCentrePlane) : ℝ :=
  fullCentreGraphFluxCentralDifference (‖p‖^2) (inner ℝ k n)
    (inner ℝ p k) (inner ℝ p n)


/-- Changing a full-centre gradient by `e` changes the quadratic flux
coefficient by at most the bilinear perturbation bound. -/
theorem fullCentreVectorQuadraticFlux_perturb
    (p q e k n : FullCentrePlane) (hpq : p = q + e)
    (hk : ‖k‖ ≤ 1) (hn : ‖n‖ ≤ 1) :
    |fullCentreVectorQuadraticFlux p k n - fullCentreVectorQuadraticFlux q k n| ≤
      3 * ‖e‖ * (‖p‖ + ‖q‖) := by
  have hkn : |inner ℝ k n| ≤ 1 := by
    calc
      |inner ℝ k n| ≤ ‖k‖ * ‖n‖ := abs_real_inner_le_norm k n
      _ ≤ 1 * 1 := mul_le_mul hk hn (norm_nonneg n) (by norm_num)
      _ = 1 := by norm_num
  have hnormdiff : |‖p‖^2 - ‖q‖^2| ≤ ‖e‖ * (‖p‖ + ‖q‖) := by
    have he : ‖p - q‖ = ‖e‖ := by rw [hpq]; simp
    calc
      |‖p‖^2 - ‖q‖^2| = |(‖p‖ - ‖q‖) * (‖p‖ + ‖q‖)| := by
        congr 1
        ring
      _ = |‖p‖ - ‖q‖| * (‖p‖ + ‖q‖) := by
        rw [abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg p) (norm_nonneg q))]
      _ ≤ ‖e‖ * (‖p‖ + ‖q‖) := by
        exact mul_le_mul_of_nonneg_right
          ((abs_norm_sub_norm_le p q).trans_eq he) (by positivity)
  have hpkdiff : |inner ℝ p k - inner ℝ q k| ≤ ‖e‖ := by
    have hi : inner ℝ p k - inner ℝ q k = inner ℝ e k := by
      rw [hpq, inner_add_left]
      ring
    rw [hi]
    calc
      |inner ℝ e k| ≤ ‖e‖ * ‖k‖ := abs_real_inner_le_norm e k
      _ ≤ ‖e‖ * 1 := mul_le_mul_of_nonneg_left hk (norm_nonneg e)
      _ = ‖e‖ := by ring
  have hpndiff : |inner ℝ p n - inner ℝ q n| ≤ ‖e‖ := by
    have hi : inner ℝ p n - inner ℝ q n = inner ℝ e n := by
      rw [hpq, inner_add_left]
      ring
    rw [hi]
    calc
      |inner ℝ e n| ≤ ‖e‖ * ‖n‖ := abs_real_inner_le_norm e n
      _ ≤ ‖e‖ * 1 := mul_le_mul_of_nonneg_left hn (norm_nonneg e)
      _ = ‖e‖ := by ring
  have hpn : |inner ℝ p n| ≤ ‖p‖ := by
    calc
      |inner ℝ p n| ≤ ‖p‖ * ‖n‖ := abs_real_inner_le_norm p n
      _ ≤ ‖p‖ * 1 := mul_le_mul_of_nonneg_left hn (norm_nonneg p)
      _ = ‖p‖ := by ring
  have hqk : |inner ℝ q k| ≤ ‖q‖ := by
    calc
      |inner ℝ q k| ≤ ‖q‖ * ‖k‖ := abs_real_inner_le_norm q k
      _ ≤ ‖q‖ * 1 := mul_le_mul_of_nonneg_left hk (norm_nonneg q)
      _ = ‖q‖ := by ring
  have hprod :
      |inner ℝ p k * inner ℝ p n - inner ℝ q k * inner ℝ q n| ≤
        ‖e‖ * ‖p‖ + ‖q‖ * ‖e‖ := by
    have hid : inner ℝ p k * inner ℝ p n - inner ℝ q k * inner ℝ q n =
        (inner ℝ p k - inner ℝ q k) * inner ℝ p n +
          inner ℝ q k * (inner ℝ p n - inner ℝ q n) := by ring
    calc
      _ = |(inner ℝ p k - inner ℝ q k) * inner ℝ p n +
          inner ℝ q k * (inner ℝ p n - inner ℝ q n)| := by rw [hid]
      _ ≤ |inner ℝ p k - inner ℝ q k| * |inner ℝ p n| +
          |inner ℝ q k| * |inner ℝ p n - inner ℝ q n| := by
            calc
              _ ≤ |(inner ℝ p k - inner ℝ q k) * inner ℝ p n| +
                  |inner ℝ q k * (inner ℝ p n - inner ℝ q n)| := abs_add_le _ _
              _ = _ := by rw [abs_mul, abs_mul]
      _ ≤ ‖e‖ * ‖p‖ + ‖q‖ * ‖e‖ := by
        exact add_le_add (mul_le_mul hpkdiff hpn (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul hqk hpndiff (abs_nonneg _) (norm_nonneg _))
  unfold fullCentreVectorQuadraticFlux fullCentreGraphFluxQuadraticTerm
  calc
    |(‖p‖^2 * inner ℝ k n - 2 * inner ℝ p k * inner ℝ p n) -
        (‖q‖^2 * inner ℝ k n - 2 * inner ℝ q k * inner ℝ q n)|
        ≤ |‖p‖^2 - ‖q‖^2| * |inner ℝ k n| +
          2 * |inner ℝ p k * inner ℝ p n - inner ℝ q k * inner ℝ q n| := by
            have hid :
                (‖p‖^2 * inner ℝ k n - 2 * inner ℝ p k * inner ℝ p n) -
                  (‖q‖^2 * inner ℝ k n - 2 * inner ℝ q k * inner ℝ q n) =
                (‖p‖^2 - ‖q‖^2) * inner ℝ k n -
                  2 * (inner ℝ p k * inner ℝ p n - inner ℝ q k * inner ℝ q n) := by ring
            rw [hid]
            calc
              _ = |(‖p‖^2 - ‖q‖^2) * inner ℝ k n +
                  -(2 * (inner ℝ p k * inner ℝ p n - inner ℝ q k * inner ℝ q n))| := by congr 1
              _ ≤ |(‖p‖^2 - ‖q‖^2) * inner ℝ k n| +
                  |-(2 * (inner ℝ p k * inner ℝ p n - inner ℝ q k * inner ℝ q n))| := abs_add_le _ _
              _ = _ := by
                simp [abs_mul]
    _ ≤ ‖e‖ * (‖p‖ + ‖q‖) * 1 +
        2 * (‖e‖ * ‖p‖ + ‖q‖ * ‖e‖) := by
          exact add_le_add
            (mul_le_mul hnormdiff hkn (abs_nonneg _) (mul_nonneg (norm_nonneg _) (by positivity)))
            (mul_le_mul_of_nonneg_left hprod (by norm_num))
    _ = 3 * ‖e‖ * (‖p‖ + ‖q‖) := by ring


end Steklov.Realization.Analytic


