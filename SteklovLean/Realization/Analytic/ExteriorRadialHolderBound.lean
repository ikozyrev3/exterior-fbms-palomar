module

public import SteklovLean.Realization.Analytic.AnnularHolderBridge
public import SteklovLean.Realization.Analytic.AnnularHolderGluing
public import SteklovLean.Realization.Analytic.RadialLocalGlobalHolder

@[expose] public section

/-! Separate sup and Holder control on the full exterior, using all-scale
annular bounds and the actual zero outer trace. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set

theorem exterior_radial_holder_bound {S : Set ℂ} (hS : Convex ℝ S) (h0 : (0:ℂ)∈S)
    {R M K : ℝ} (hR : 0<R) (hR1 : R≤1) (hM : 0≤M) (hK : 0≤K)
    {α : ℝ≥0} (hα1 : (α : ℝ)≤1) (F : ℂ → ℝ)
    (hv : ∀ x∈S, R≤‖x‖ → ‖x‖≤2*(1:ℝ) → |F x|≤M)
    (hl : ∀ s, R≤s → s≤1 → ∀ x∈S, s≤‖x‖ → ‖x‖≤2*s →
      ∀ y∈S, s≤‖y‖ → ‖y‖≤2*s → |F x-F y|≤K*dist x y^(α : ℝ))
    (hz : ∀ x∈S, 2≤‖x‖ → F x=0)
    {x y : ℂ} (hxS : x∈S) (hx : R≤‖x‖) (hyS : y∈S) (hy : R≤‖y‖) :
    |F x-F y|≤2*max K (2*M/R^(α : ℝ))*dist x y^(α : ℝ) := by
  let C := max K (2*M/R^(α : ℝ))
  have hC : 0≤C := hK.trans (le_max_left _ _)
  have band {u v : ℂ} (huS : u∈S) (hu : R≤‖u‖) (hu2 : ‖u‖≤2)
      (hvS : v∈S) (hv0 : R≤‖v‖) (hv2 : ‖v‖≤2) : |F u-F v|≤C*dist u v^(α : ℝ) :=
    radial_local_global_holder_bound hR hR1 hM hK F hv hl huS hu (by simpa using hu2) hvS hv0 (by simpa using hv2)
  have cross {u v : ℂ} (huS : u∈S) (hu : R≤‖u‖) (hu2 : ‖u‖≤2)
      (hvS : v∈S) (hv2 : 2<‖v‖) : |F u-F v|≤2*C*dist u v^(α : ℝ) := by
    obtain ⟨z,hzS,hzn,huz,hzv⟩ := exists_radial_annular_bridge hS h0 (by norm_num : (0:ℝ)<2) huS hvS hu2 hv2.le
    have hb := band huS hu hu2 hzS (by rw [hzn]; linarith) (by rw [hzn])
    rw [hz z hzS (by rw [hzn])] at hb
    rw [hz v hvS hv2.le]
    have hd := holder_distance_double_le hα1 dist_nonneg dist_nonneg huz
    have halg (a b : ℝ) : a*(2*b)=2*a*b := by ring
    exact hb.trans ((mul_le_mul_of_nonneg_left hd hC).trans_eq (halg _ _))
  by_cases hx2 : ‖x‖≤2
  · by_cases hy2 : ‖y‖≤2
    · exact (band hxS hx hx2 hyS hy hy2).trans
        (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _))
    · exact cross hxS hx hx2 hyS (lt_of_not_ge hy2)
  · by_cases hy2 : ‖y‖≤2
    · simpa only [abs_sub_comm,dist_comm] using cross hyS hy hy2 hxS (lt_of_not_ge hx2)
    · rw [hz x hxS (le_of_not_ge hx2),hz y hyS (le_of_not_ge hy2),sub_self,abs_zero]
      positivity

end Steklov.Realization.Analytic
