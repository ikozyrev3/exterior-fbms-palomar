module

public import SteklovLean.Realization.Analytic.ExteriorRadialClamp
public import SteklovLean.Realization.Analytic.FilledSourceStripBound

@[expose] public section

/-! For lem:lift, full centres: a bounded linear extension of Hölder functions from the exterior `‖z‖ ≥ R` of a full
disk to the plane (lem:extension). The exterior of a full disk is not a retract of the plane, so the extension is
the radial projection to the exterior times a cutoff that vanishes for `‖z‖ ≤ R/2`. At scale `R` its norm is at most
four, uniformly in `R`. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set

def fullClosedExterior (R : ℝ) : Set ℂ := {z | R ≤ ‖z‖}

/-- The cutoff: `0` for `‖z‖ ≤ R/2`, `1` for `‖z‖ ≥ R`. -/
def fullExteriorCutoff (R : ℝ) (z : ℂ) : ℝ := max 0 (min 1 (2 * ‖z‖ / R - 1))

theorem fullExteriorCutoff_nonneg (R : ℝ) (z : ℂ) : 0 ≤ fullExteriorCutoff R z := le_max_left _ _

theorem fullExteriorCutoff_le_one (R : ℝ) (z : ℂ) : fullExteriorCutoff R z ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem fullExteriorCutoff_eq_one {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : R ≤ ‖z‖) : fullExteriorCutoff R z = 1 := by
  have h : 1 ≤ 2 * ‖z‖ / R - 1 := by
    have : 2 ≤ 2 * ‖z‖ / R := by rw [le_div_iff₀ hR]; linarith
    linarith
  rw [fullExteriorCutoff, min_eq_left h, max_eq_right zero_le_one]

theorem fullExteriorCutoff_eq_zero {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : 2 * ‖z‖ ≤ R) : fullExteriorCutoff R z = 0 := by
  have h : 2 * ‖z‖ / R - 1 ≤ 0 := by
    have : 2 * ‖z‖ / R ≤ 1 := by rw [div_le_iff₀ hR]; linarith
    linarith
  exact max_eq_left ((min_le_right _ _).trans h)

theorem abs_fullExteriorCutoff_sub_le {R : ℝ} (hR : 0 < R) (z w : ℂ) :
    |fullExteriorCutoff R z - fullExteriorCutoff R w| ≤ 2 / R * dist z w := by
  have h1 : |fullExteriorCutoff R z - fullExteriorCutoff R w| ≤ |2 * ‖z‖ / R - 1 - (2 * ‖w‖ / R - 1)| := by
    unfold fullExteriorCutoff
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  refine h1.trans ?_
  rw [show 2 * ‖z‖ / R - 1 - (2 * ‖w‖ / R - 1) = 2 / R * (‖z‖ - ‖w‖) by ring, abs_mul,
    abs_of_pos (by positivity : 0 < 2 / R), dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le z w) (by positivity)

/-- The cutoff is Hölder with constant `(2/R)^α`. -/
theorem abs_fullExteriorCutoff_sub_le_rpow {R a : ℝ} (hR : 0 < R) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (z w : ℂ) :
    |fullExteriorCutoff R z - fullExteriorCutoff R w| ≤ (2 / R) ^ a * dist z w ^ a := by
  have h0 := abs_nonneg (fullExteriorCutoff R z - fullExteriorCutoff R w)
  have h1 : |fullExteriorCutoff R z - fullExteriorCutoff R w| ≤ 1 := abs_le.mpr
    ⟨by linarith [fullExteriorCutoff_nonneg R z, fullExteriorCutoff_le_one R w],
      by linarith [fullExteriorCutoff_nonneg R w, fullExteriorCutoff_le_one R z]⟩
  rw [← Real.mul_rpow (by positivity) dist_nonneg]
  refine le_trans ?_ (Real.rpow_le_rpow h0 (abs_fullExteriorCutoff_sub_le hR z w) ha0)
  rcases h0.eq_or_lt with h | h
  · rw [← h]; exact Real.rpow_nonneg le_rfl _
  · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge h h1 ha1

theorem exteriorRadialClamp_mem {R : ℝ} {z : ℂ} (hz : 0 < ‖z‖) : exteriorRadialClamp R z ∈ fullClosedExterior R := by
  change R ≤ _
  rw [exteriorRadialClamp_norm hz]; exact le_max_right _ _

open Classical in
/-- The value at the radial projection. -/
def fullExteriorProjectionValue {R : ℝ} {α : ℝ≥0} (q : Source (fullClosedExterior R) α) (z : ℂ) : ℝ :=
  if h : 0 < ‖z‖ then values q ⟨exteriorRadialClamp R z, exteriorRadialClamp_mem h⟩ else 0

theorem abs_fullExteriorProjectionValue_le {R : ℝ} {α : ℝ≥0} (q : Source (fullClosedExterior R) α) (z : ℂ) :
    |fullExteriorProjectionValue q z| ≤ ‖values q‖ := by
  unfold fullExteriorProjectionValue
  split_ifs with h
  · exact (values q).norm_coe_le_norm _
  · rw [abs_zero]; exact norm_nonneg _

def fullExteriorExtensionValue {R : ℝ} {α : ℝ≥0} (q : Source (fullClosedExterior R) α) (z : ℂ) : ℝ :=
  fullExteriorCutoff R z * fullExteriorProjectionValue q z

theorem abs_fullExteriorExtensionValue_le {R : ℝ} {α : ℝ≥0} (q : Source (fullClosedExterior R) α) (z : ℂ) :
    |fullExteriorExtensionValue q z| ≤ ‖values q‖ := by
  unfold fullExteriorExtensionValue
  rw [abs_mul, abs_of_nonneg (fullExteriorCutoff_nonneg R z)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (fullExteriorCutoff_le_one R z)).trans
    (abs_fullExteriorProjectionValue_le q z)

/-- The Hölder constant of the extension. -/
def fullExteriorHolderBound {R : ℝ} {α : ℝ≥0} (q : Source (fullClosedExterior R) α) : ℝ :=
  (2 / R) ^ (α : ℝ) * ‖values q‖ + 2 ^ (α : ℝ) * ‖quotient q‖

theorem fullExteriorExtension_holder {R : ℝ} (hR : 0 < R) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (q : Source (fullClosedExterior R) α) (z w : ℂ) :
    |fullExteriorExtensionValue q z - fullExteriorExtensionValue q w| ≤
      fullExteriorHolderBound q * dist z w ^ (α : ℝ) := by
  have hd : 0 ≤ dist z w ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
  have hQ : 0 ≤ 2 ^ (α : ℝ) * ‖quotient q‖ := by positivity
  have hχ := abs_fullExteriorCutoff_sub_le_rpow hR α.coe_nonneg hα1 z w
  have hV : |fullExteriorCutoff R z - fullExteriorCutoff R w| * ‖values q‖ ≤
      (2 / R) ^ (α : ℝ) * ‖values q‖ * dist z w ^ (α : ℝ) :=
    (mul_le_mul_of_nonneg_right hχ (norm_nonneg _)).trans_eq (by ring)
  have hsplit : (2 / R) ^ (α : ℝ) * ‖values q‖ * dist z w ^ (α : ℝ) ≤
      fullExteriorHolderBound q * dist z w ^ (α : ℝ) := by
    unfold fullExteriorHolderBound
    exact mul_le_mul_of_nonneg_right (by linarith) hd
  unfold fullExteriorExtensionValue
  rcases le_total (2 * ‖w‖) R with hw | hw
  · rw [fullExteriorCutoff_eq_zero hR hw] at hV ⊢
    rw [zero_mul, sub_zero, abs_mul]
    rw [sub_zero] at hV
    exact ((mul_le_mul_of_nonneg_left (abs_fullExteriorProjectionValue_le q z) (abs_nonneg _)).trans hV).trans hsplit
  rcases le_total (2 * ‖z‖) R with hz | hz
  · rw [fullExteriorCutoff_eq_zero hR hz] at hV ⊢
    rw [zero_mul, zero_sub, abs_neg, abs_mul]
    rw [zero_sub, abs_neg] at hV
    exact ((mul_le_mul_of_nonneg_left (abs_fullExteriorProjectionValue_le q w) (abs_nonneg _)).trans hV).trans hsplit
  have hz0 : 0 < ‖z‖ := by linarith
  have hw0 : 0 < ‖w‖ := by linarith
  have hdiff : |fullExteriorProjectionValue q z - fullExteriorProjectionValue q w| ≤
      2 ^ (α : ℝ) * ‖quotient q‖ * dist z w ^ (α : ℝ) := by
    unfold fullExteriorProjectionValue
    rw [dif_pos hz0, dif_pos hw0]
    refine (abs_values_sub_le_quotient_norm q _ _).trans ?_
    have h1 : dist (⟨exteriorRadialClamp R z, exteriorRadialClamp_mem hz0⟩ : fullClosedExterior R)
        ⟨exteriorRadialClamp R w, exteriorRadialClamp_mem hw0⟩ ≤ 2 * dist z w := by
      rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      exact exteriorRadialClamp_dist_le hR hz hw
    have h2 := Real.rpow_le_rpow dist_nonneg h1 α.coe_nonneg
    rw [Real.mul_rpow (by norm_num) dist_nonneg] at h2
    exact (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans_eq (by ring)
  rw [show fullExteriorCutoff R z * fullExteriorProjectionValue q z -
      fullExteriorCutoff R w * fullExteriorProjectionValue q w =
      (fullExteriorCutoff R z - fullExteriorCutoff R w) * fullExteriorProjectionValue q w +
        fullExteriorCutoff R z * (fullExteriorProjectionValue q z - fullExteriorProjectionValue q w) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (fullExteriorCutoff_nonneg R z)]
  have h1 := (mul_le_mul_of_nonneg_left (abs_fullExteriorProjectionValue_le q w)
    (abs_nonneg (fullExteriorCutoff R z - fullExteriorCutoff R w))).trans hV
  have h2 := (mul_le_of_le_one_left (abs_nonneg _) (fullExteriorCutoff_le_one R z)).trans hdiff
  unfold fullExteriorHolderBound
  linarith

theorem continuous_fullExteriorExtensionValue {R : ℝ} (hR : 0 < R) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1)
    (q : Source (fullClosedExterior R) α) : Continuous (fullExteriorExtensionValue q) := by
  have hC : 0 ≤ fullExteriorHolderBound q := by unfold fullExteriorHolderBound; positivity
  have h : HolderWith (fullExteriorHolderBound q).toNNReal α (fullExteriorExtensionValue q) := by
    intro x y
    rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg]
    change _ ≤ ENNReal.ofReal (fullExteriorHolderBound q) * _
    rw [← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal (fullExteriorExtension_holder hR hα1 q x y)
  exact h.continuous (by exact_mod_cast hα)

/-- The extension as a Hölder function on the plane. -/
def fullExteriorSourceExtension {R : ℝ} (hR : 0 < R) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1)
    (q : Source (fullClosedExterior R) α) : Source ℂ α :=
  ofBounded (BoundedContinuousFunction.ofNormedAddCommGroup (fullExteriorExtensionValue q)
    (continuous_fullExteriorExtensionValue hR hα hα1 q) ‖values q‖ (abs_fullExteriorExtensionValue_le q))
    (fullExteriorHolderBound q) (fullExteriorExtension_holder hR hα1 q)

variable {R : ℝ} (hR : 0 < R) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1)

theorem fullExteriorSourceExtension_values (q : Source (fullClosedExterior R) α) (z : ℂ) :
    values (fullExteriorSourceExtension hR hα hα1 q) z = fullExteriorCutoff R z * fullExteriorProjectionValue q z := rfl

theorem fullExteriorSourceExtension_on_exterior (q : Source (fullClosedExterior R) α) (z : fullClosedExterior R) :
    values (fullExteriorSourceExtension hR hα hα1 q) z.val = values q z := by
  have hz : R ≤ ‖z.val‖ := z.property
  have hz0 : 0 < ‖z.val‖ := hR.trans_le hz
  rw [fullExteriorSourceExtension_values, fullExteriorCutoff_eq_one hR hz, one_mul]
  unfold fullExteriorProjectionValue
  rw [dif_pos hz0]
  exact congrArg _ (Subtype.ext (exteriorRadialClamp_eq hR hz))

theorem fullExteriorSourceExtension_zero_far {r : ℝ} (hRr : R ≤ r) (q : Source (fullClosedExterior R) α)
    (hq : ∀ z : fullClosedExterior R, r ≤ ‖z.val‖ → values q z = 0) (z : ℂ) (hz : r ≤ ‖z‖) :
    values (fullExteriorSourceExtension hR hα hα1 q) z = 0 :=
  (fullExteriorSourceExtension_on_exterior hR hα hα1 q ⟨z, hRr.trans hz⟩).trans (hq _ hz)

/-- At scale `R` the norm grows at most by the factor four. -/
theorem scaledNorm_fullExteriorSourceExtension_le (q : Source (fullClosedExterior R) α) :
    sourceScaledHolderNorm R (fullExteriorSourceExtension hR hα hα1 q) ≤ 4 * sourceScaledHolderNorm R q := by
  have hC : 0 ≤ fullExteriorHolderBound q := by unfold fullExteriorHolderBound; positivity
  have hv : ‖values (fullExteriorSourceExtension hR hα hα1 q)‖ ≤ ‖values q‖ :=
    (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr (abs_fullExteriorExtensionValue_le q)
  have hq : ‖quotient (fullExteriorSourceExtension hR hα hα1 q)‖ ≤ fullExteriorHolderBound q :=
    norm_quotient_le_holderConstant (C := ⟨_, hC⟩) _ (holderWith_of_real_bound _
      (fullExteriorExtension_holder hR hα1 q))
  have h2 : (2 : ℝ) ^ (α : ℝ) ≤ 2 := Real.rpow_le_self_of_one_le (by norm_num) hα1
  have hRα : R ^ (α : ℝ) * (2 / R) ^ (α : ℝ) = 2 ^ (α : ℝ) := by
    rw [← Real.mul_rpow hR.le (by positivity), mul_div_cancel₀ _ hR.ne']
  have h3 : R ^ (α : ℝ) * fullExteriorHolderBound q ≤ 2 * ‖values q‖ + 2 * (R ^ (α : ℝ) * ‖quotient q‖) := by
    unfold fullExteriorHolderBound
    have e1 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (values q))
    have e2 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ R ^ (α : ℝ) * ‖quotient q‖)
    calc _ = R ^ (α : ℝ) * (2 / R) ^ (α : ℝ) * ‖values q‖ + 2 ^ (α : ℝ) * (R ^ (α : ℝ) * ‖quotient q‖) := by ring
      _ ≤ _ := by rw [hRα]; linarith
  rw [sourceScaledHolderNorm_eq, sourceScaledHolderNorm_eq]
  have h4 := (mul_le_mul_of_nonneg_left hq (Real.rpow_nonneg hR.le (α : ℝ))).trans h3
  have h5 : 0 ≤ R ^ (α : ℝ) * ‖quotient q‖ := by positivity
  linarith [norm_nonneg (values q)]

theorem norm_fullExteriorSourceExtension_le (q : Source (fullClosedExterior R) α) :
    ‖fullExteriorSourceExtension hR hα hα1 q‖ ≤ (1 + (2 / R) ^ (α : ℝ) + 2 ^ (α : ℝ)) * ‖q‖ := by
  have h1 : ‖values q‖ ≤ ‖q‖ := by rw [norm_source_eq]; exact le_max_left _ _
  have h2 : ‖quotient q‖ ≤ ‖q‖ := by rw [norm_source_eq]; exact le_max_right _ _
  have h3 : 0 ≤ (2 / R) ^ (α : ℝ) := by positivity
  have h4 : (0 : ℝ) ≤ 2 ^ (α : ℝ) := by positivity
  have h5 : fullExteriorHolderBound q ≤ ((2 / R) ^ (α : ℝ) + 2 ^ (α : ℝ)) * ‖q‖ := by
    unfold fullExteriorHolderBound
    linarith [mul_le_mul_of_nonneg_left h1 h3, mul_le_mul_of_nonneg_left h2 h4]
  have hn := norm_nonneg q
  have h6 : 0 ≤ ((2 / R) ^ (α : ℝ) + 2 ^ (α : ℝ)) * ‖q‖ := by positivity
  refine norm_source_le_of_real_bounds _ (by positivity) (fun z => ?_) (fun z w => ?_)
  · exact (abs_fullExteriorExtensionValue_le q z).trans (by linarith)
  · exact (fullExteriorExtension_holder hR hα1 q z w).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _))

/-- **The bounded linear extension into a full hole.** -/
def fullExteriorSourceExtensionCLM : Source (fullClosedExterior R) α →L[ℝ] Source ℂ α :=
  LinearMap.mkContinuous
    { toFun := fullExteriorSourceExtension hR hα hα1
      map_add' := fun p q => source_ext fun z => by
        change _ * fullExteriorProjectionValue (p + q) z =
          _ * fullExteriorProjectionValue p z + _ * fullExteriorProjectionValue q z
        rw [← mul_add]
        congr 1
        unfold fullExteriorProjectionValue
        split_ifs with h
        · rfl
        · rw [add_zero]
      map_smul' := fun c q => source_ext fun z => by
        change _ * fullExteriorProjectionValue (c • q) z = c * (_ * fullExteriorProjectionValue q z)
        rw [mul_left_comm]
        congr 1
        unfold fullExteriorProjectionValue
        split_ifs with h
        · rfl
        · rw [mul_zero] }
    (1 + (2 / R) ^ (α : ℝ) + 2 ^ (α : ℝ)) (norm_fullExteriorSourceExtension_le hR hα hα1)


end Steklov.Realization.Analytic
