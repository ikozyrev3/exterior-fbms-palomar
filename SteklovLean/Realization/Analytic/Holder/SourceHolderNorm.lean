module

public import SteklovLean.Realization.Analytic.Holder.Source

@[expose] public section

/-! Exact identification of the bounded difference-quotient norm with the
standard Mathlib Holder seminorm, on arbitrary metric source domains. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
variable {X : Type*} [MetricSpace X]

theorem holderWith_of_real_bound {α C : ℝ≥0} (f : X → ℝ)
    (h : ∀ x y, |f x-f y|≤(C : ℝ)*dist x y^(α : ℝ)) : HolderWith C α f := by
  intro x y
  rw [edist_dist,edist_dist]
  have hb := ENNReal.ofReal_le_ofReal (h x y)
  simpa only [Real.dist_eq,ENNReal.ofReal_mul C.coe_nonneg,ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg] using hb

theorem source_values_holderWith_quotient {α : ℝ≥0} (f : Source X α) :
    HolderWith ‖quotient f‖₊ α (values f) := by
  apply holderWith_of_real_bound
  intro x y
  by_cases hxy : x=y
  · subst y
    simp only [sub_self,abs_zero]
    positivity
  · let p : OffDiagonal X := ⟨(x,y),hxy⟩
    have hd : 0<dist x y^(α : ℝ) := Real.rpow_pos_of_pos (dist_pos.mpr hxy) _
    have he := f.property p
    change quotient f p*dist x y^(α : ℝ)=values f x-values f y at he
    rw [← he,abs_mul,abs_of_pos hd]
    exact mul_le_mul_of_nonneg_right ((quotient f).norm_coe_le_norm p) hd.le

theorem source_values_memHolder {α : ℝ≥0} (f : Source X α) :
    MemHolder α (values f) := (source_values_holderWith_quotient f).memHolder

theorem norm_quotient_le_holderConstant {α C : ℝ≥0} (f : Source X α)
    (h : HolderWith C α (values f)) : ‖quotient f‖≤(C : ℝ) := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro p
  have hd : 0<dist p.val.1 p.val.2^(α : ℝ) :=
    Real.rpow_pos_of_pos (dist_pos.mpr p.property) _
  rw [quotient_eq,Real.norm_eq_abs,abs_div,abs_of_pos hd]
  exact (div_le_iff₀ hd).mpr (by simpa only [Real.dist_eq] using h.dist_le p.val.1 p.val.2)

theorem norm_quotient_eq_nnHolderNorm {α : ℝ≥0} (f : Source X α) :
    ‖quotient f‖=(nnHolderNorm α (values f) : ℝ) := by
  apply le_antisymm
  · exact norm_quotient_le_holderConstant f (source_values_memHolder f).holderWith
  · exact_mod_cast (source_values_holderWith_quotient f).nnholderNorm_le

theorem norm_source_eq_max_nnHolderNorm {α : ℝ≥0} (f : Source X α) :
    ‖f‖=max ‖values f‖ (nnHolderNorm α (values f) : ℝ) := by
  rw [norm_source_eq,norm_quotient_eq_nnHolderNorm]

theorem norm_source_le_sum_nnHolderNorm {α : ℝ≥0} (f : Source X α) :
    ‖f‖≤‖values f‖+(nnHolderNorm α (values f) : ℝ) := by
  rw [norm_source_eq_max_nnHolderNorm]
  exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (norm_nonneg _))

theorem sum_nnHolderNorm_le_two_norm_source {α : ℝ≥0} (f : Source X α) :
    ‖values f‖+(nnHolderNorm α (values f) : ℝ)≤2*‖f‖ := by
  have hv : ‖values f‖≤‖f‖ := norm_fst_le f.val
  have hq : (nnHolderNorm α (values f) : ℝ)≤‖f‖ := by
    rw [← norm_quotient_eq_nnHolderNorm]
    exact norm_snd_le f.val
  linarith

end Steklov.Realization.Analytic.Holder
