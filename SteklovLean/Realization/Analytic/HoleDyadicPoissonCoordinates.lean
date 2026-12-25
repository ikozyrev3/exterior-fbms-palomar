module

public import SteklovLean.Realization.Analytic.Holder.CirclePoissonWeightedSource
public import SteklovLean.Realization.Analytic.HoleExteriorPoisson

@[expose] public section

/-! Nonexpanding logarithmic coordinates for genuine joint dyadic annulus data. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_a41c9bba_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

abbrev HoleDyadicCylinder := Icc (1 : ℝ) 2 × AddCircle (2*Real.pi)

theorem abs_log_sub_le_sub_on_one {x y : ℝ} (hx : 1≤x) (hy : 1≤y) :
    |Real.log x-Real.log y|≤|x-y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t (ht : t∈Ici (1 : ℝ)) => (Real.hasDerivAt_log (ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ)<1) ht))).hasDerivWithinAt)
    (fun t (ht : t∈Ici (1 : ℝ)) => (show ‖t⁻¹‖≤(1 : ℝ) by
      rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (lt_of_lt_of_le (by norm_num : (0 : ℝ)<1) ht)),← one_div]
      exact (div_le_one (lt_of_lt_of_le (by norm_num : (0 : ℝ)<1) ht)).mpr ht))
    (convex_Ici (1 : ℝ)) hy hx
  simpa only [Real.norm_eq_abs,one_mul] using h

def holeDyadicLogMap (R s : ℝ) : C(HoleDyadicCylinder,GlobalAngularCylinder) :=
  ⟨fun p => (Real.log (s/R)+Real.log p.1.val,p.2),
    (continuous_const.add ((continuous_subtype_val.comp continuous_fst).log
      (fun p => ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ)<1) p.1.property.1)))).prodMk continuous_snd⟩

theorem holeDyadicLogMap_lipschitz (R s : ℝ) : LipschitzWith 1 (holeDyadicLogMap R s) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  change max |(Real.log (s/R)+Real.log p.1.val)-(Real.log (s/R)+Real.log q.1.val)|
    (dist p.2 q.2)≤(1 : ℝ)*max |p.1.val-q.1.val| (dist p.2 q.2)
  rw [one_mul,add_sub_add_left_eq_sub]
  exact max_le_max (abs_log_sub_le_sub_on_one p.1.property.1 q.1.property.1) le_rfl

def holeDyadicWeightedPoissonSource {α : ℝ≥0} (hα1 : (α : ℝ)<1)
    (R s : ℝ) (q : Source (AddCircle (2*Real.pi)) α)
    (hmean : (∫ θ, values q θ ∂AddCircle.haarAddCircle)=0) : Source HoleDyadicCylinder α :=
  nonexpandingSourcePullback (holeDyadicLogMap R s) (holeDyadicLogMap_lipschitz R s)
    (weightedPoissonJointSource hα1 (δ := 1) (by norm_num) le_rfl q hmean)

theorem norm_holeDyadicWeightedPoissonSource_le {α : ℝ≥0} (hα1 : (α : ℝ)<1)
    (R s : ℝ) (q : Source (AddCircle (2*Real.pi)) α)
    (hmean : (∫ θ, values q θ ∂AddCircle.haarAddCircle)=0) :
    ‖holeDyadicWeightedPoissonSource hα1 R s q hmean‖≤weightedPoissonJointConstant α*‖q‖ :=
  (norm_nonexpandingSourcePullback_le _ _ _).trans
    (norm_weightedPoissonJointSource_le hα1 (δ := 1) (by norm_num) le_rfl q hmean)

theorem holeDyadicWeightedPoissonSource_values {R s : ℝ} (hR : 0<R) (hs : R≤s)
    {α : ℝ≥0} (hα1 : (α : ℝ)<1) (q : Source (AddCircle (2*Real.pi)) α)
    (hmean : (∫ θ, values q θ ∂AddCircle.haarAddCircle)=0) (p : HoleDyadicCylinder) :
    values (holeDyadicWeightedPoissonSource hα1 R s q hmean) p=
      (s*p.1.val/R)*holeExteriorPoissonContinuous hR ⟨values q,(values q).continuous⟩
        ⟨s*p.1.val,by exact hs.trans (le_mul_of_one_le_right (hR.trans_le hs).le p.1.property.1)⟩ p.2 := by
  have hs0 := hR.trans_le hs
  have hx0 : 0<p.1.val := lt_of_lt_of_le (by norm_num : (0 : ℝ)<1) p.1.property.1
  have he : Real.log (s/R)+Real.log p.1.val=Real.log (s*p.1.val/R) := by
    rw [← Real.log_mul (div_ne_zero hs0.ne' hR.ne') hx0.ne']
    congr 1
    ring
  have hprod : R≤s*p.1.val := hs.trans (le_mul_of_one_le_right hs0.le p.1.property.1)
  have ht : 0≤Real.log (s*p.1.val/R) := Real.log_nonneg ((one_le_div hR).mpr hprod)
  have hval := weightedPoissonJointSource_values hα1 (δ := 1) (by norm_num) le_rfl q hmean
    ((Real.log (s/R)+Real.log p.1.val),p.2)
  change _=_ at hval
  change values (weightedPoissonJointSource hα1 (δ := 1) (by norm_num) le_rfl q hmean)
    (Real.log (s/R)+Real.log p.1.val,p.2)=_
  rw [hval,one_mul,he]
  rw [Real.exp_log (div_pos (mul_pos hs0 hx0) hR)]
  change _*circlePoissonFamily (Real.exp (-(max 0 (Real.log (s*p.1.val/R))))) _ p.2=_
  rw [max_eq_right ht,Real.exp_neg,Real.exp_log (div_pos (mul_pos hs0 hx0) hR)]
  change _*circlePoissonFamily _ _ p.2=_*circlePoissonFamily (R/(s*p.1.val)) _ p.2
  rw [inv_div]
  congr 2

end Steklov.Realization.Analytic
