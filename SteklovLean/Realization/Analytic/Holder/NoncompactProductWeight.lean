module

public import SteklovLean.Realization.Analytic.Holder.ProductWeight

@[expose] public section

/-! Product-weight source construction on arbitrary metric factors, with
actual bounded values in place of a compact-domain shortcut. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic.Holder
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

def noncompactProductWeightValues {α : ℝ≥0} (k : Y → ℝ) (hk : Continuous k)
    (hb : ∀ y, |k y|≤1) (q : Source X α) : X × Y →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun p => values q p.1*k p.2)
    (((values q).continuous.comp continuous_fst).mul (hk.comp continuous_snd)) ‖q‖ (fun p => by
      rw [Real.norm_eq_abs,abs_mul]
      exact (mul_le_mul (abs_values_le_norm q p.1) (hb p.2) (abs_nonneg _) (norm_nonneg q)).trans_eq (mul_one _))

def noncompactProductWeightSource {α : ℝ≥0} (k : Y → ℝ) (hk : Continuous k)
    (K : ℝ) (hK : 0≤K) (hb : ∀ y, |k y|≤1)
    (hh : ∀ y z, |k y-k z|≤K*dist y z^(α : ℝ)) (q : Source X α) : Source (X × Y) α :=
  ofBounded (noncompactProductWeightValues k hk hb q) ((1+K)*‖q‖)
    (productWeight_holder k K hK hb hh q)


theorem norm_noncompactProductWeightSource_le {α : ℝ≥0} (k : Y → ℝ) (hk : Continuous k)
    (K : ℝ) (hK : 0≤K) (hb : ∀ y, |k y|≤1)
    (hh : ∀ y z, |k y-k z|≤K*dist y z^(α : ℝ)) (q : Source X α) :
    ‖noncompactProductWeightSource k hk K hK hb hh q‖≤(1+K)*‖q‖ := by
  apply (norm_ofBounded_le _ (by positivity) _).trans
  apply max_le _ le_rfl
  have hn : ‖noncompactProductWeightValues k hk hb q‖≤‖q‖ := by
    apply (BoundedContinuousFunction.norm_le (norm_nonneg q)).mpr
    intro p
    change |values q p.1*k p.2|≤‖q‖
    rw [abs_mul]
    exact (mul_le_mul (abs_values_le_norm q p.1) (hb p.2) (abs_nonneg _) (norm_nonneg q)).trans_eq (mul_one _)
  exact hn.trans (by nlinarith only [mul_nonneg hK (norm_nonneg q)])

end Steklov.Realization.Analytic.Holder
