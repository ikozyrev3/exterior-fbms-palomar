module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import SteklovLean.Realization.Analytic.AnnularHolderBridge
public import SteklovLean.Realization.Analytic.AnnularHolderGluing

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic.Holder
end Steklov.Realization.Analytic.Holder

@[expose] public section

/-! Adjacent-annulus Holder gluing for genuine normed-valued fields,
including continuous bilinear Hessian operators. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set

theorem normed_holder_cross_bridge_bound {X G : Type*} [MetricSpace X] [NormedAddCommGroup G]
    {α : ℝ≥0} (hα1 : (α : ℝ)≤1) (F : X→G) {K : ℝ} (hK : 0≤K) (x y z : X)
    (hx : ‖F x-F z‖≤K*dist x z^(α : ℝ)) (hy : ‖F z-F y‖≤K*dist z y^(α : ℝ))
    (hxd : dist x z≤2*dist x y) (hyd : dist z y≤dist x y) :
    ‖F x-F y‖≤3*K*dist x y^(α : ℝ) := by
  have hp := holder_distance_double_le hα1 dist_nonneg dist_nonneg hxd
  have hq := Real.rpow_le_rpow dist_nonneg hyd α.coe_nonneg
  have h1 := hx.trans (mul_le_mul_of_nonneg_left hp hK)
  have h2 := hy.trans (mul_le_mul_of_nonneg_left hq hK)
  have ht : ‖F x-F y‖≤‖F x-F z‖+‖F z-F y‖ := by
    rw [show F x-F y=(F x-F z)+(F z-F y) by abel]
    exact norm_add_le _ _
  exact ht.trans ((add_le_add h1 h2).trans_eq (by ring))

theorem normed_annular_holder_glue_bound {G : Type*} [NormedAddCommGroup G]
    {S : Set ℂ} (hS : Convex ℝ S) (h0 : (0:ℂ)∈S)
    {a r b K : ℝ} (hr : 0<r) (har : a≤r) (hrb : r≤b) (hK : 0≤K)
    {α : ℝ≥0} (hα1 : (α : ℝ)≤1) (F : ℂ→G)
    (hinner : ∀ x∈S, a≤‖x‖ → ‖x‖≤r → ∀ y∈S, a≤‖y‖ → ‖y‖≤r →
      ‖F x-F y‖≤K*dist x y^(α : ℝ))
    (houter : ∀ x∈S, r≤‖x‖ → ‖x‖≤b → ∀ y∈S, r≤‖y‖ → ‖y‖≤b →
      ‖F x-F y‖≤K*dist x y^(α : ℝ))
    {x y : ℂ} (hxS : x∈S) (hx0 : a≤‖x‖) (hx1 : ‖x‖≤b)
    (hyS : y∈S) (hy0 : a≤‖y‖) (hy1 : ‖y‖≤b) :
    ‖F x-F y‖≤3*K*dist x y^(α : ℝ) := by
  have cross : ∀ u∈S, a≤‖u‖ → ‖u‖≤r → ∀ v∈S, r≤‖v‖ → ‖v‖≤b →
      ‖F u-F v‖≤3*K*dist u v^(α : ℝ) := by
    intro u hu hu0 hu1 v hv hv0 hv1
    obtain ⟨z,hz,hzn,hzu,hzv⟩ := exists_radial_annular_bridge hS h0 hr hu hv hu1 hv0
    exact normed_holder_cross_bridge_bound hα1 F hK u v z
      (hinner u hu hu0 hu1 z hz (by rw [hzn]; exact har) (by rw [hzn]))
      (houter z hz (by rw [hzn]) (by rw [hzn]; exact hrb) v hv hv0 hv1) hzu hzv
  by_cases hxr : ‖x‖≤r
  · by_cases hyr : ‖y‖≤r
    · have h := hinner x hxS hx0 hxr y hyS hy0 hyr
      nlinarith [mul_nonneg hK (Real.rpow_nonneg (dist_nonneg : 0≤dist x y) (α : ℝ))]
    · exact cross x hxS hx0 hxr y hyS (le_of_not_ge hyr) hy1
  · by_cases hyr : ‖y‖≤r
    · simpa only [norm_sub_rev,dist_comm] using cross y hyS hy0 hyr x hxS (le_of_not_ge hxr) hx1
    · have h := houter x hxS (le_of_not_ge hxr) hx1 y hyS (le_of_not_ge hyr) hy1
      nlinarith [mul_nonneg hK (Real.rpow_nonneg (dist_nonneg : 0≤dist x y) (α : ℝ))]


end Steklov.Realization.Analytic
