module

public import SteklovLean.Realization.Analytic.AnnularHolderBridge
public import SteklovLean.Realization.Analytic.AnnularHolderGluing
public import SteklovLean.Realization.Analytic.Holder.SourceHolderNorm

@[expose] public section

/-! Extension by zero through the outer circle in a genuine convex
coordinate domain, with quantitative Holder control. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic
open Holder Set

theorem exists_outer_zero_source_extension {S : Set ℂ} (hS : Convex ℝ S) (h0 : (0:ℂ)∈S)
    {R b : ℝ} (hb : 0<b) (hRb : R≤b) {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1)
    (f : Source {z : ℂ // z∈S ∧ R≤‖z‖ ∧ ‖z‖≤b} α)
    (hf : ∀ z, ‖z.val‖=b → values f z=0) :
    ∃ q : Source {z : ℂ // z∈S ∧ R≤‖z‖} α,
      (∀ z, values q ⟨z.val,z.property.1,z.property.2.1⟩=values f z) ∧
      (∀ z, b≤‖z.val‖ → values q z=0) ∧ ‖q‖≤2*‖f‖ := by
  classical
  let E := {z : ℂ // z∈S ∧ R≤‖z‖}
  let F : E → ℝ := fun z => if h : ‖z.val‖≤b then values f ⟨z.val,z.property.1,z.property.2,h⟩ else 0
  have hi (z : E) (hz : ‖z.val‖≤b) : F z=values f ⟨z.val,z.property.1,z.property.2,hz⟩ := by
    simp only [F,dite_eq_left hz]
  have ho (z : E) (hz : b<‖z.val‖) : F z=0 := by simp only [F,dite_eq_right (not_le.mpr hz)]
  have hv (z : E) : |F z|≤‖f‖ := by
    by_cases hz : ‖z.val‖≤b
    · rw [hi z hz]; exact abs_values_le_norm f _
    · rw [ho z (lt_of_not_ge hz),abs_zero]; exact norm_nonneg _
  have cross (x y : E) (hx : ‖x.val‖≤b) (hy : b<‖y.val‖) :
      |F x-F y|≤2*‖f‖*dist x y^(α : ℝ) := by
    obtain ⟨z,hz,hzn,hxd,hyd⟩ := exists_radial_annular_bridge hS h0 hb x.property.1 y.property.1 hx hy.le
    let za : {z : ℂ // z∈S ∧ R≤‖z‖ ∧ ‖z‖≤b} :=
      ⟨z,hz,by rw [hzn]; exact hRb,by rw [hzn]⟩
    have hz0 := hf za hzn
    have hh := values_holder_bound f ⟨x.val,x.property.1,x.property.2,hx⟩ za
    have hd := holder_distance_double_le hα1 dist_nonneg dist_nonneg hxd
    rw [hi x hx,ho y hy,sub_zero]
    rw [hz0,sub_zero] at hh
    have heq (a c : ℝ) : a*(2*c)=2*a*c := by ring
    exact hh.trans ((mul_le_mul_of_nonneg_left hd (norm_nonneg f)).trans_eq (heq _ _))
  have hh (x y : E) : |F x-F y|≤2*‖f‖*dist x y^(α : ℝ) := by
    by_cases hx : ‖x.val‖≤b
    · by_cases hy : ‖y.val‖≤b
      · rw [hi x hx,hi y hy]
        have h := values_holder_bound f ⟨x.val,x.property.1,x.property.2,hx⟩ ⟨y.val,y.property.1,y.property.2,hy⟩
        exact h.trans (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg f]) (Real.rpow_nonneg dist_nonneg _))
      · exact cross x y hx (lt_of_not_ge hy)
    · by_cases hy : ‖y.val‖≤b
      · simpa only [abs_sub_comm,dist_comm] using cross y x hy (lt_of_not_ge hx)
      · rw [ho x (lt_of_not_ge hx),ho y (lt_of_not_ge hy),sub_self,abs_zero]
        positivity
  have hHolder : HolderWith ⟨2*‖f‖,by positivity⟩ α F := holderWith_of_real_bound F hh
  let fB : E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup F
    (hHolder.continuous (by exact_mod_cast hα)) ‖f‖ (fun x => by simpa only [Real.norm_eq_abs] using hv x)
  have hfB : ‖fB‖≤‖f‖ := BoundedContinuousFunction.norm_le (norm_nonneg f) |>.mpr (by
    intro x
    exact hv x)
  refine ⟨ofBounded fB (2*‖f‖) hh,?_,?_,?_⟩
  · intro z
    exact hi ⟨z.val,z.property.1,z.property.2.1⟩ z.property.2.2
  · intro z hz
    change F z=0
    by_cases heq : ‖z.val‖=b
    · rw [hi z heq.le]; exact hf _ heq
    · exact ho z (lt_of_le_of_ne hz (Ne.symm heq))
  · exact (norm_ofBounded_le fB (by positivity : 0≤2*‖f‖) hh).trans
      (max_le (hfB.trans (by linarith [norm_nonneg f])) le_rfl)

end Steklov.Realization.Analytic
