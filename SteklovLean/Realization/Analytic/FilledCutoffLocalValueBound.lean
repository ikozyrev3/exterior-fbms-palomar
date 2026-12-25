module

public import SteklovLean.Realization.Analytic.FilledIntervalCutoffJet

@[expose] public section

/-! Local scalar data suffice for global bounds of an actual compact
radial product. No bound on the original function outside the strip. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set

theorem filledIntervalCutoffField_value_range (k l r t : ℝ) :
    0≤filledIntervalCutoffField k l r 0 t ∧ filledIntervalCutoffField k l r 0 t≤1 := by
  unfold filledIntervalCutoffField
  split_ifs
  · simpa only [filledScaledCutoffField,pow_zero,one_mul,filledRadialCutoffDerivative,iteratedDeriv_zero] using
      (show 0≤filledRadialCutoffProfile (k*(t-l)) ∧ filledRadialCutoffProfile (k*(t-l))≤1 from
        ⟨filledRadialCutoffProfile.nonneg,filledRadialCutoffProfile.le_one⟩)
  · simpa only [filledScaledCutoffField,pow_zero,one_mul,filledRadialCutoffDerivative,iteratedDeriv_zero] using
      (show 0≤filledRadialCutoffProfile (k*(t-r)) ∧ filledRadialCutoffProfile (k*(t-r))≤1 from
        ⟨filledRadialCutoffProfile.nonneg,filledRadialCutoffProfile.le_one⟩)
  · norm_num
  · norm_num

theorem filledIntervalCutoff_product_local_value_bound {a k l r δ A : ℝ} {α : ℝ≥0}
    (hα1 : (α : ℝ)≤1) (hk : 0≤k) (hlr : l≤r) (hδ : 0<δ) (hgap : 2<k*δ)
    (U : FilledC2HolderJet a α) (hA : 0≤A)
    (hv : ∀ p : FilledCylinder a, p.1.val∈Icc (l-δ) (r+δ) → |values (U.val 0) p|≤A)
    (p : FilledCylinder a) :
    |values ((filledC2JetProduct (filledIntervalCutoffJet hα1 hk hlr) U).val 0) p|≤A := by
  by_cases hp : p.1.val∈Icc (l-δ) (r+δ)
  · rw [filledC2JetProduct_value,abs_mul]
    have hrange := filledIntervalCutoffField_value_range k l r p.1.val
    have hχ : |values ((filledIntervalCutoffJet hα1 hk hlr).val 0) p|≤1 := by
      change |filledIntervalCutoffField k l r 0 p.1.val|≤1
      rw [abs_of_nonneg hrange.1]
      exact hrange.2
    exact (mul_le_mul hχ (hv p hp) (abs_nonneg _) (by norm_num : (0 : ℝ)≤1)).trans_eq (one_mul A)
  · have hz : values ((filledIntervalCutoffJet hα1 hk hlr).val 0) p=0 := by
      by_cases hL : l-δ≤p.1.val
      · have hR : r+δ<p.1.val := lt_of_not_ge (fun h => hp ⟨hL,h⟩)
        apply filledIntervalCutoffJet_zero_right hα1 hk hlr p (by linarith) _ 0
        rw [abs_of_nonneg (mul_nonneg hk (by linarith : 0≤p.1.val-r))]
        nlinarith only [hgap,mul_nonneg hk (show 0≤p.1.val-r-δ by linarith)]
      · have hL' : p.1.val<l-δ := lt_of_not_ge hL
        apply filledIntervalCutoffJet_zero_left hα1 hk hlr p (by linarith) _ 0
        rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hk (by linarith : p.1.val-l≤0))]
        nlinarith only [hgap,mul_nonneg hk (show 0≤l-δ-p.1.val by linarith)]
    rw [filledC2JetProduct_value,hz,zero_mul,abs_zero]
    exact hA

end Steklov.Realization.Analytic
