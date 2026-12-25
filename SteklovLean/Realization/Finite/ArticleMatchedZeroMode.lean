module

public import SteklovLean.Realization.Finite.ArticleMatchedModeSum

@[expose] public section

/-! A global lower estimate using the outgoing slope beyond the last full pole. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField
open FraserSargentProperEmbedding (HalfCylinder)

variable {U V : Type} [Fintype U] [Fintype V] {d c τ t T : ℝ}
variable {A : FiniteDoublingData c U V}

omit [Fintype V] in
theorem full_growth_lower (hc : 0 < c) (hc1 : c < 1) (ht : Real.artanh c ≤ t)
    (hh : ∀ i, ((A.fullPole i).val.1 : ℝ) ≤ T) (hf : ∀ i, 0 ≤ A.fullWeight i) :
    (∑ i, A.fullWeight i * radialW (A.fullPole i).val.1) * (max (t-T) 0 * radialW t) ≤
      ∑ i, A.fullWeight i * zeroGrowth (A.fullPole i).val.1 t := by
  have pos (x) (hx : Real.artanh c ≤ x) : 0 ≤ radialW x :=
    hc.le.trans ((radialW_boundary hc hc1).symm.le.trans (radialW_strictMono.monotone hx))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  unfold zeroGrowth
  rw [mul_assoc, mul_comm (radialW (A.fullPole i).val.1)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (max_le_max (sub_le_sub_left (hh i) t) le_rfl) (pos _ ht))
    (pos _ (A.fullPole i).val.1.property)) (hf i)

def modeBase (A : FiniteDoublingData c U V) :=
  2*c*A.background + (∑ j, A.boundaryWeight j)/2

theorem doublingModeLower_bound (hc : 0 < c) (hc1 : c < 1) (hd : 0 < d)
    (he : criticality c = d) (ht : Real.artanh c ≤ t) (hT : Real.artanh c ≤ T)
    (hh : ∀ i, ((A.fullPole i).val.1 : ℝ) ≤ T) (hf : ∀ i, 0 ≤ A.fullWeight i)
    (hB : 0 ≤ modeBase A) (hτ : 0 < τ) (hs : 0 < doublingSlope τ d A) :
    c * modeBase A - d * |A.background| * (1 + (T - Real.artanh c)) ≤
      d * doublingModeLower A d t := by
  let S := ∑ i, A.fullWeight i * radialW (A.fullPole i).val.1
  have hr : c ≤ radialW t :=
    (radialW_boundary hc hc1).symm.le.trans (radialW_strictMono.monotone ht)
  have h1 := le_trans (le_abs_self _) (radialW_abs_le_one t)
  have hs' : A.background ≤ S := by
    unfold doublingSlope at hs
    rw [he,div_mul_eq_mul_div, mul_neg,neg_div,mul_div_cancel_right₀ _ hd.ne'] at hs
    exact by linarith [pos_of_mul_pos_right hs hτ.le]
  let m := max (t-T) 0
  let a := Real.artanh c
  have hm : 0 ≤ m := le_max_right _ _
  have hw : 0 ≤ radialW t := hc.le.trans hr
  have hu : 0 ≤ t-a-m := sub_nonneg.mpr (max_le (by unfold a; linarith) (sub_nonneg.mpr ht))
  have hv : (t-a-m)*radialW t ≤ T-a :=
    (mul_le_of_le_one_right hu h1).trans (by linarith [show t-T ≤ m from le_max_left _ _])
  have hcost : A.background * ((t-a-m)*radialW t) ≤ |A.background| * (T-a) :=
    mul_le_mul (le_abs_self _) hv (mul_nonneg hu hw) (abs_nonneg _)
  have hg : A.background * (m*radialW t) ≤
      ∑ i, A.fullWeight i * zeroGrowth (A.fullPole i).val.1 t :=
    (mul_le_mul_of_nonneg_right hs' (mul_nonneg hm hw)).trans (full_growth_lower hc hc1 ht hh hf)
  have hb := mul_le_mul_of_nonneg_right hr hB
  unfold doublingModeLower
  rw [← Finset.sum_mul,upsilon,he,mul_add d,mul_add d,← mul_assoc d,mul_div_cancel₀ _ hd.ne',
    show d * ((∑ j, A.boundaryWeight j) * (radialW t / (2*d))) =
      (∑ j, A.boundaryWeight j) * radialW t / 2 by field_simp]
  unfold modeBase at hb ⊢
  unfold a at hcost
  linarith only [hb,mul_le_mul_of_nonneg_left hcost hd.le,mul_le_mul_of_nonneg_left hg hd.le,
    mul_le_mul_of_nonneg_left (neg_abs_le A.background) hd.le]

end SteklovLean.Realization.Finite.BridgeScale
