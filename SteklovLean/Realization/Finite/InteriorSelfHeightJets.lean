module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import SteklovLean.Realization.Finite.GreenPoleRegularPartIdentification
public import SteklovLean.Realization.Finite.SelfForceAllOrdersBound

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Every actual offset jet of the scaled original interior self regular
value has a linear bound. The original all-orders self limit supplies the bound. -/
theorem criticalInteriorSelfHeight_allOrders_linear_rate (m : ℕ)
    {K : Set ℝ} (hK : IsCompact K) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ x ∈ K,
      |iteratedDeriv m (fun u : ℝ => d*selfForceR1 (realizationCriticalParameter d)
        (realizationCriticalHeight d+u)) x| ≤ d := by
  have he := (Metric.tendstoUniformlyOn_iff.mp
    (selfForceR1_critical_offset_allOrders_compact_uniform_limit m hK)) 1 (by norm_num)
  filter_upwards [he,self_mem_nhdsWithin] with d hd hdpos
  intro x hx
  have hp : 0 < d := hdpos
  have hb := hd x hx
  simp only [dist_zero_left,Real.norm_eq_abs] at hb
  rw [iteratedDeriv_const_mul_field,abs_mul,abs_of_pos hp]
  exact (mul_lt_mul_of_pos_left hb hp).le.trans_eq (mul_one d)

/-- The preceding scalar is exactly the native self regular value at every
original moving pole; pole membership is the original strict cylinder carrier. -/
theorem criticalInteriorSelfHeight_native_linear_rate {K : Set ℝ} (hK : IsCompact K) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ x ∈ K,
      ∀ p : InteriorCylinderPole (realizationCriticalParameter d),
        (p.1.1 : ℝ) = realizationCriticalHeight d+x →
        |d*interiorCylinderPoleRegularPart (realizationCriticalParameter d) p p.1| ≤ d := by
  filter_upwards [criticalInteriorSelfHeight_allOrders_linear_rate 0 hK,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
      with d hb hdpos hdhalf
  intro x hx p hp
  have hc := realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hdpos,by linarith⟩)
  rw [interiorCylinderPoleRegularPart_at_pole hc.1 hc.2 p,hp]
  exact hb x hx


end SteklovLean.Realization.Finite


