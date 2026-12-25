module

public import SteklovLean.Realization.Analytic.Holder.Source

@[expose] public section

/-! # Multiplication of longitudinal Hölder data by a fixed angular weight
The maximum product metric controls both component distances. The actual
multiplication map is bounded linear between the complete Hölder carriers.
-/

open scoped NNReal BoundedContinuousFunction
noncomputable section
namespace Steklov.Realization.Analytic.Holder
variable {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]

def productWeightValues {α : ℝ≥0} (k : Y → ℝ) (hk : Continuous k) (q : Source X α) : X × Y →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun p => values q p.1 * k p.2, ((values q).continuous.comp continuous_fst).mul (hk.comp continuous_snd)⟩

omit [CompactSpace X] [CompactSpace Y] in
theorem productWeight_holder {α : ℝ≥0} (k : Y → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ y, |k y| ≤ 1) (hh : ∀ y y', |k y - k y'| ≤ K * dist y y' ^ (α : ℝ))
    (q : Source X α) (p p' : X × Y) :
    |values q p.1 * k p.2 - values q p'.1 * k p'.2| ≤ (1 + K) * ‖q‖ * dist p p' ^ (α : ℝ) := by
  have hd1 : dist p.1 p'.1 ^ (α : ℝ) ≤ dist p p' ^ (α : ℝ) :=
    Real.rpow_le_rpow dist_nonneg (by rw [Prod.dist_eq]; exact le_max_left _ _) α.coe_nonneg
  have hd2 : dist p.2 p'.2 ^ (α : ℝ) ≤ dist p p' ^ (α : ℝ) :=
    Real.rpow_le_rpow dist_nonneg (by rw [Prod.dist_eq]; exact le_max_right _ _) α.coe_nonneg
  have hq := (values_holder_bound q p.1 p'.1).trans (mul_le_mul_of_nonneg_left hd1 (norm_nonneg q))
  have hk := (hh p.2 p'.2).trans (mul_le_mul_of_nonneg_left hd2 hK)
  have hA := mul_le_mul_of_nonneg_left (hb p.2) (abs_nonneg (values q p.1 - values q p'.1))
  have hB := mul_le_mul (abs_values_le_norm q p'.1) hk (abs_nonneg _) (norm_nonneg q)
  have heq : values q p.1 * k p.2 - values q p'.1 * k p'.2 =
      (values q p.1 - values q p'.1) * k p.2 + values q p'.1 * (k p.2 - k p'.2) := by ring
  rw [heq]
  have ht := abs_add_le ((values q p.1 - values q p'.1) * k p.2) (values q p'.1 * (k p.2 - k p'.2))
  simp only [abs_mul, mul_one] at ht hA
  calc
    _ ≤ _ := ht
    _ ≤ |values q p.1 - values q p'.1| + ‖q‖ * (K * dist p p' ^ (α : ℝ)) := add_le_add hA hB
    _ ≤ ‖q‖ * dist p p' ^ (α : ℝ) + ‖q‖ * (K * dist p p' ^ (α : ℝ)) := add_le_add hq le_rfl
    _ = _ := by ring

def productWeightSource {α : ℝ≥0} (k : Y → ℝ) (hk : Continuous k) (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ y, |k y| ≤ 1) (hh : ∀ y y', |k y - k y'| ≤ K * dist y y' ^ (α : ℝ))
    (q : Source X α) : Source (X × Y) α :=
  ofBounded (productWeightValues k hk q) ((1 + K) * ‖q‖) (productWeight_holder k K hK hb hh q)

@[simp] theorem productWeightSource_apply {α : ℝ≥0} (k : Y → ℝ) (hk : Continuous k) (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ y, |k y| ≤ 1) (hh : ∀ y y', |k y - k y'| ≤ K * dist y y' ^ (α : ℝ))
    (q : Source X α) (p : X × Y) : values (productWeightSource k hk K hK hb hh q) p = values q p.1 * k p.2 := rfl

theorem norm_productWeightSource_le {α : ℝ≥0} (k : Y → ℝ) (hk : Continuous k) (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ y, |k y| ≤ 1) (hh : ∀ y y', |k y - k y'| ≤ K * dist y y' ^ (α : ℝ))
    (q : Source X α) : ‖productWeightSource k hk K hK hb hh q‖ ≤ (1 + K) * ‖q‖ := by
  have hC : 0 ≤ (1 + K) * ‖q‖ := mul_nonneg (add_nonneg (by norm_num) hK) (norm_nonneg q)
  apply (norm_ofBounded_le _ hC _).trans
  apply max_le _ le_rfl
  have hn : ‖productWeightValues k hk q‖ ≤ ‖q‖ := by
    apply (BoundedContinuousFunction.norm_le (norm_nonneg q)).2
    intro p
    change |values q p.1 * k p.2| ≤ ‖q‖
    rw [abs_mul]
    exact (mul_le_mul (abs_values_le_norm q p.1) (hb p.2) (abs_nonneg _) (norm_nonneg q)).trans_eq (mul_one _)
  exact hn.trans (by nlinarith only [mul_nonneg hK (norm_nonneg q)])

def productWeightLinear {α : ℝ≥0} (k : Y → ℝ) (hk : Continuous k) (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ y, |k y| ≤ 1) (hh : ∀ y y', |k y - k y'| ≤ K * dist y y' ^ (α : ℝ)) :
    Source X α →ₗ[ℝ] Source (X × Y) α where
  toFun := productWeightSource k hk K hK hb hh
  map_add' q r := by
    apply source_ext
    intro p
    change (values q p.1 + values r p.1) * k p.2 = values q p.1 * k p.2 + values r p.1 * k p.2
    ring
  map_smul' c q := by
    apply source_ext
    intro p
    change (c * values q p.1) * k p.2 = c * (values q p.1 * k p.2)
    ring

def productWeightCLM {α : ℝ≥0} (k : Y → ℝ) (hk : Continuous k) (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ y, |k y| ≤ 1) (hh : ∀ y y', |k y - k y'| ≤ K * dist y y' ^ (α : ℝ)) :
    Source X α →L[ℝ] Source (X × Y) α :=
  LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Source X α) (F := Source (X × Y) α)
    (productWeightLinear k hk K hK hb hh) (1 + K) (norm_productWeightSource_le k hk K hK hb hh)

instance productWeightOperatorNorm (α : ℝ≥0) : Norm (Source X α →L[ℝ] Source (X × Y) α) :=
  ContinuousLinearMap.hasOpNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Source X α)
    (F := Source (X × Y) α) (σ₁₂ := RingHom.id ℝ)

theorem norm_productWeightCLM_le {α : ℝ≥0} (k : Y → ℝ) (hk : Continuous k) (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ y, |k y| ≤ 1) (hh : ∀ y y', |k y - k y'| ≤ K * dist y y' ^ (α : ℝ)) :
    ‖productWeightCLM (X := X) k hk K hK hb hh‖ ≤ 1 + K := by
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (by norm_num) hK)
  intro q
  exact norm_productWeightSource_le k hk K hK hb hh q

end Steklov.Realization.Analytic.Holder
