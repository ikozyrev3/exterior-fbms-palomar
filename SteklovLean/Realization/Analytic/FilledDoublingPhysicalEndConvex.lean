module

public import SteklovLean.Realization.Analytic.FilledDoublingCentreEndDomain

@[expose] public section

/-! The actual physical coordinate end is a convex half-plane containing
its admissible centre, so the annular bridge stays in the true end. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Neck Set

def filledDoublingComplexEndDomain (d k : ℝ) (base : ℝ × ℝ) : Set ℂ :=
  {z | Complex.equivRealProdCLM z∈filledDoublingCentreEndDomain d k base}

theorem mem_filledDoublingComplexEndDomain_iff {d k : ℝ} (hk : 0<k) (base : ℝ × ℝ) (z : ℂ) :
    z∈filledDoublingComplexEndDomain d k base ↔ k*(filledDoublingA d-base.1)≤z.re :=
  mem_filledDoublingCentreEndDomain_iff hk base (Complex.equivRealProdCLM z)

theorem convex_filledDoublingComplexEndDomain {d k : ℝ} (hk : 0<k) (base : ℝ × ℝ) :
    Convex ℝ (filledDoublingComplexEndDomain d k base) := by
  intro x hx y hy a b ha hb hab
  rw [mem_filledDoublingComplexEndDomain_iff hk] at hx hy ⊢
  have he : (a • x+b • y).re=a*x.re+b*y.re := by simp
  rw [he]
  have h1 := mul_le_mul_of_nonneg_left hx ha
  have h2 := mul_le_mul_of_nonneg_left hy hb
  calc
    _ = a*(k*(filledDoublingA d-base.1))+b*(k*(filledDoublingA d-base.1)) := by rw [← add_mul,hab,one_mul]
    _ ≤ _ := add_le_add h1 h2

theorem zero_mem_filledDoublingComplexEndDomain {d k : ℝ} (hk : 0<k) (base : ℝ × ℝ)
    (hbase : filledDoublingA d≤base.1) : (0 : ℂ)∈filledDoublingComplexEndDomain d k base := by
  rw [mem_filledDoublingComplexEndDomain_iff hk]
  exact mul_nonpos_of_nonneg_of_nonpos hk.le (sub_nonpos.mpr hbase)


end Steklov.Realization.Analytic
