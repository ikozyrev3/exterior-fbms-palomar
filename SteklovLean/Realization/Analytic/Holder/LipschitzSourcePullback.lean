module

public import SteklovLean.Realization.Analytic.Holder.SourceExtension

@[expose] public section

/-! Genuine source pullback under arbitrary Lipschitz coordinate maps,
with separate supremum/seminorm bounds and explicit scaled patch radii. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem lipschitzSource_holder_bound {α L : ℝ≥0} (φ : C(X,Y)) (hφ : LipschitzWith L φ)
    (q : Source Y α) (x y : X) :
    |values q (φ x)-values q (φ y)|≤
      ((L : ℝ)^(α : ℝ)*‖quotient q‖)*dist x y^(α : ℝ) := by
  have hq := (source_values_holderWith_quotient q).dist_le (φ x) (φ y)
  have hd := Real.rpow_le_rpow dist_nonneg (hφ.dist_le_mul x y) α.coe_nonneg
  rw [Real.mul_rpow L.coe_nonneg dist_nonneg] at hd
  have h := mul_le_mul_of_nonneg_left hd (norm_nonneg (quotient q))
  have hn : |values q (φ x)-values q (φ y)|≤‖quotient q‖*dist (φ x) (φ y)^(α : ℝ) := by
    simpa only [Real.dist_eq] using! hq
  exact hn.trans (h.trans_eq (by ring))

def lipschitzSourcePullback {α L : ℝ≥0} (φ : C(X,Y)) (hφ : LipschitzWith L φ)
    (q : Source Y α) : Source X α :=
  ofBounded ((values q).compContinuous φ) ((L : ℝ)^(α : ℝ)*‖quotient q‖)
    (lipschitzSource_holder_bound φ hφ q)

theorem lipschitzSourcePullback_values {α L : ℝ≥0} (φ : C(X,Y)) (hφ : LipschitzWith L φ)
    (q : Source Y α) (x : X) :
    values (lipschitzSourcePullback φ hφ q) x=values q (φ x) := rfl

theorem norm_values_lipschitzSourcePullback_le {α L : ℝ≥0} (φ : C(X,Y)) (hφ : LipschitzWith L φ)
    (q : Source Y α) : ‖values (lipschitzSourcePullback φ hφ q)‖≤‖values q‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
  intro x
  exact (values q).norm_coe_le_norm (φ x)

theorem norm_quotient_lipschitzSourcePullback_le {α L : ℝ≥0} (φ : C(X,Y)) (hφ : LipschitzWith L φ)
    (q : Source Y α) :
    ‖quotient (lipschitzSourcePullback φ hφ q)‖≤(L : ℝ)^(α : ℝ)*‖quotient q‖ := by
  have hc : 0≤(L : ℝ)^(α : ℝ)*‖quotient q‖ := mul_nonneg (by positivity) (norm_nonneg _)
  exact norm_quotient_le_holderConstant (lipschitzSourcePullback φ hφ q)
    (holderWith_of_real_bound (C := ⟨_,hc⟩) _ (lipschitzSource_holder_bound φ hφ q))

theorem norm_lipschitzSourcePullback_le {α L : ℝ≥0} (φ : C(X,Y)) (hφ : LipschitzWith L φ)
    (q : Source Y α) :
    ‖lipschitzSourcePullback φ hφ q‖≤max 1 ((L : ℝ)^(α : ℝ))*‖q‖ := by
  rw [norm_source_eq]
  apply max_le
  · exact (norm_values_lipschitzSourcePullback_le φ hφ q).trans
      ((norm_fst_le q.val).trans (by
        simpa only [one_mul] using! mul_le_mul_of_nonneg_right (le_max_left 1 ((L : ℝ)^(α : ℝ))) (norm_nonneg q)))
  · exact (norm_quotient_lipschitzSourcePullback_le φ hφ q).trans
      ((mul_le_mul_of_nonneg_left (norm_snd_le q.val) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (le_max_right 1 ((L : ℝ)^(α : ℝ))) (norm_nonneg q)))

def lipschitzSourcePullbackLinear (α L : ℝ≥0) (φ : C(X,Y)) (hφ : LipschitzWith L φ) :
    Source Y α →ₗ[ℝ] Source X α where
  toFun := lipschitzSourcePullback φ hφ
  map_add' _ _ := source_ext (fun _ => rfl)
  map_smul' _ _ := source_ext (fun _ => rfl)

def lipschitzSourcePullbackCLM (α L : ℝ≥0) (φ : C(X,Y)) (hφ : LipschitzWith L φ) :
    Source Y α →L[ℝ] Source X α :=
  (lipschitzSourcePullbackLinear α L φ hφ).mkContinuous (max 1 ((L : ℝ)^(α : ℝ)))
    (norm_lipschitzSourcePullback_le φ hφ)

theorem lipschitzSourcePullback_scaled_norm_le {α L : ℝ≥0} (φ : C(X,Y)) (hφ : LipschitzWith L φ)
    (q : Source Y α) {R T : ℝ} (hR : 0≤R) (hRT : R*(L : ℝ)≤T) :
    sourceScaledHolderNorm R (lipschitzSourcePullback φ hφ q)≤sourceScaledHolderNorm T q := by
  rw [sourceScaledHolderNorm_eq,sourceScaledHolderNorm_eq]
  apply add_le_add (norm_values_lipschitzSourcePullback_le φ hφ q)
  calc
    _ ≤ R^(α : ℝ)*((L : ℝ)^(α : ℝ)*‖quotient q‖) :=
      mul_le_mul_of_nonneg_left (norm_quotient_lipschitzSourcePullback_le φ hφ q) (by positivity)
    _ = (R*(L : ℝ))^(α : ℝ)*‖quotient q‖ := by
      rw [Real.mul_rpow hR L.coe_nonneg]; ring
    _ ≤ T^(α : ℝ)*‖quotient q‖ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (mul_nonneg hR L.coe_nonneg) hRT α.coe_nonneg) (norm_nonneg _)

end Steklov.Realization.Analytic.Holder
