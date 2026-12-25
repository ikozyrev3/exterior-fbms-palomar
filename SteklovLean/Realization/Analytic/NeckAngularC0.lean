module

public import Mathlib.Analysis.PSeries
public import SteklovLean.Realization.Analytic.NeckAngularModes

@[expose] public section

/-! # Uniform C⁰ synthesis of the actual higher angular modes
The majorant is derived from the general cylinder source, not assumed.
The sum contains the cosine/sine frequencies n+2. Zero and first modes are
separate. No twice differentiated series or C²,α inverse is asserted here.
-/

open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder

abbrev AngularCylinder (S : ℝ) := Set.Icc (-S) S × AddCircle (2 * Real.pi)

theorem angularSourceCoefficient_coarse_bound {S : ℝ} {α : ℝ≥0} (q : AngularSource S α)
    (sine : Bool) (n : ℕ) (t : Set.Icc (-S) S) :
    |values (angularSourceCoefficient q sine n) t| ≤ 2 * ‖q‖ := by
  have hc : ‖angularSourceCoefficient q sine n‖ ≤ 2 * ‖q‖ := by
    cases sine
    · exact (cosineSourceCLM (2 * Real.pi) α (n : ℤ)).le_opNorm q |>.trans
        (mul_le_mul_of_nonneg_right (norm_cosineSourceCLM_le (X := Set.Icc (-S) S) _ α _) (norm_nonneg q))
    · exact (sineSourceCLM (2 * Real.pi) α (n : ℤ)).le_opNorm q |>.trans
        (mul_le_mul_of_nonneg_right (norm_sineSourceCLM_le (X := Set.Icc (-S) S) _ α _) (norm_nonneg q))
  exact (abs_values_le_norm _ t).trans hc

theorem angularParticularMode_quadratic_bound {S : ℝ} (hS : 0 < S) {α : ℝ≥0}
    (q : AngularSource S α) (sine : Bool) (n : ℕ) (hn : 2 ≤ n) (t : Set.Icc (-S) S) :
    |angularParticularMode hS.le q sine n t| ≤ 4 * ‖q‖ / (n : ℝ) ^ 2 := by
  have hk : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hd : 0 < (n : ℝ) ^ 2 - 2 := by nlinarith
  have h := abs_finiteModeSolution_zero_boundary_le hk hS
    (mul_nonneg (by norm_num) (norm_nonneg q))
    (values (angularSourceCoefficient q sine n)).continuous (angularSourceCoefficient_coarse_bound q sine n) t
  apply h.trans
  apply (div_le_div_iff₀ hd (sq_pos_of_pos hn0)).2
  nlinarith [mul_nonneg (norm_nonneg q) (show 0 ≤ (n : ℝ) ^ 2 - 4 by nlinarith)]

/-- One actual cosine/sine pair of frequency n+2. -/
def higherAngularTerm {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (q : AngularSource S α)
    (n : ℕ) (p : AngularCylinder S) : ℝ :=
  angularParticularMode hS q false (n + 2) p.1 * circleCosine (2 * Real.pi) ((n + 2 : ℕ) : ℤ) p.2 +
    angularParticularMode hS q true (n + 2) p.1 * circleSine (2 * Real.pi) ((n + 2 : ℕ) : ℤ) p.2

def higherAngularMajorant {S : ℝ} {α : ℝ≥0} (q : AngularSource S α) (n : ℕ) : ℝ :=
  8 * ‖q‖ * (1 / ((n + 2 : ℕ) : ℝ) ^ 2)

theorem higherAngularTerm_bound {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (q : AngularSource S α)
    (n : ℕ) (p : AngularCylinder S) : ‖higherAngularTerm hS.le q n p‖ ≤ higherAngularMajorant q n := by
  have hc := angularParticularMode_quadratic_bound hS q false (n + 2) (by omega) p.1
  have hs := angularParticularMode_quadratic_bound hS q true (n + 2) (by omega) p.1
  have h1 := mul_le_mul_of_nonneg_left (abs_circleCosine_le_one (2 * Real.pi) ((n + 2 : ℕ) : ℤ) p.2)
    (abs_nonneg (angularParticularMode hS.le q false (n + 2) p.1))
  have h2 := mul_le_mul_of_nonneg_left (abs_circleSine_le_one (2 * Real.pi) ((n + 2 : ℕ) : ℤ) p.2)
    (abs_nonneg (angularParticularMode hS.le q true (n + 2) p.1))
  have ht := abs_add_le
    (angularParticularMode hS.le q false (n + 2) p.1 * circleCosine (2 * Real.pi) ((n + 2 : ℕ) : ℤ) p.2)
    (angularParticularMode hS.le q true (n + 2) p.1 * circleSine (2 * Real.pi) ((n + 2 : ℕ) : ℤ) p.2)
  simp only [abs_mul] at ht
  change |higherAngularTerm hS.le q n p| ≤ _
  unfold higherAngularTerm higherAngularMajorant
  calc
    _ ≤ _ := ht
    _ ≤ |angularParticularMode hS.le q false (n + 2) p.1| +
        |angularParticularMode hS.le q true (n + 2) p.1| :=
      add_le_add (by simpa only [mul_one] using h1) (by simpa only [mul_one] using h2)
    _ ≤ 4 * ‖q‖ / ((n + 2 : ℕ) : ℝ) ^ 2 + 4 * ‖q‖ / ((n + 2 : ℕ) : ℝ) ^ 2 := add_le_add hc hs
    _ = _ := by ring

theorem summable_higherAngularMajorant {S : ℝ} {α : ℝ≥0} (q : AngularSource S α) :
    Summable (higherAngularMajorant q) := by
  have hs : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) := Real.summable_one_div_nat_pow.mpr (by norm_num)
  exact ((summable_nat_add_iff 2).mpr hs).mul_left (8 * ‖q‖)

theorem continuous_higherAngularTerm {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (q : AngularSource S α)
    (n : ℕ) : Continuous (higherAngularTerm hS q n) := by
  have hc := (angularParticularMode_c2 hS q false (n + 2) (by omega)).continuous
  have hs := (angularParticularMode_c2 hS q true (n + 2) (by omega)).continuous
  have ht : Continuous (fun p : AngularCylinder S => (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
  exact ((hc.comp ht).mul ((continuous_circleCosine _ _).comp continuous_snd)).add
    ((hs.comp ht).mul ((continuous_circleSine _ _).comp continuous_snd))

def higherAngularSum {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (q : AngularSource S α)
    (p : AngularCylinder S) : ℝ := ∑' n : ℕ, higherAngularTerm hS q n p

theorem summable_higherAngularTerm {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (q : AngularSource S α)
    (p : AngularCylinder S) : Summable (fun n => higherAngularTerm hS.le q n p) :=
  (summable_higherAngularMajorant q).of_norm_bounded (fun n => higherAngularTerm_bound hS q n p)


theorem continuous_higherAngularSum {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (q : AngularSource S α) :
    Continuous (higherAngularSum hS.le q) :=
  continuous_tsum (continuous_higherAngularTerm hS.le q) (summable_higherAngularMajorant q)
    (higherAngularTerm_bound hS q)

theorem higherAngularSum_bound {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (q : AngularSource S α)
    (p : AngularCylinder S) : |higherAngularSum hS.le q p| ≤ ∑' n : ℕ, higherAngularMajorant q n :=
  tsum_of_norm_bounded (summable_higherAngularMajorant q).hasSum (fun n => higherAngularTerm_bound hS q n p)


/-- A fixed finite p-series constant, independent of S, α and q. -/
def higherAngularC0Constant : ℝ := ∑' n : ℕ, 8 * (1 / ((n + 2 : ℕ) : ℝ) ^ 2)

theorem higherAngularC0Constant_nonneg : 0 ≤ higherAngularC0Constant := by
  apply tsum_nonneg
  intro n
  positivity

theorem higherAngularSum_uniform_bound {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (q : AngularSource S α)
    (p : AngularCylinder S) : |higherAngularSum hS.le q p| ≤ higherAngularC0Constant * ‖q‖ := by
  apply (higherAngularSum_bound hS q p).trans_eq
  calc
    _ = ∑' n : ℕ, (8 * (1 / ((n + 2 : ℕ) : ℝ) ^ 2)) * ‖q‖ := by
      apply tsum_congr
      intro n
      unfold higherAngularMajorant
      ring
    _ = higherAngularC0Constant * ‖q‖ := tsum_mul_right


end Steklov.Realization.Analytic.Neck
