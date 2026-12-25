module

public import Mathlib.Analysis.Normed.Group.Tannery
public import SteklovLean.Realization.Finite.BoundaryHeightNativeJets

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Finset MeasureTheory
open scoped Topology
namespace SteklovLean.Realization.Finite.BoundaryCollar

/-- The radial extension of the shifted kernel, including the radius factor
from the first harmonic. -/
def kernel (a ρ θ : ℝ) : ℝ :=
  ∫ r : ℝ in 0..1, -(r ^ a) * (ρ * boundaryRadialResolvent (ρ*r) θ)

theorem trace {a θ : ℝ} (ha : -1 < a) (ht : 0 < θ) (ht' : θ < 2*Real.pi) :
    kernel a 1 θ = boundaryShiftKernel a θ := by
  simp only [kernel, one_mul, boundaryShiftKernel_eq_radialIntegral ha ht ht']

def term (a ρ θ : ℝ) (k : ℕ) : ℝ :=
  -(ρ^(k+1) * Real.cos (((k+1 : ℕ) : ℝ)*θ)) / (((k+1 : ℕ) : ℝ)+a)

theorem moment {a : ℝ} (ha : -1 < a) (ρ θ : ℝ) (N : ℕ) :
    (∫ r : ℝ in 0..1, -(r ^ a) * (ρ * boundaryRadialCosinePartial N (ρ*r) θ)) =
      ∑ k ∈ range N, term a ρ θ k := by
  have he : (fun r : ℝ => -(r ^ a) * (ρ * boundaryRadialCosinePartial N (ρ*r) θ)) =
      (fun r : ℝ => ∑ k ∈ range N, -(r^a*r^k)*(ρ^(k+1)*Real.cos (((k+1 : ℕ) : ℝ)*θ))) := by
    funext r
    rw [boundaryRadialCosinePartial, mul_sum, mul_sum]
    apply sum_congr rfl
    intro k _
    rw [mul_pow,pow_succ]
    ring
  rw [he, intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_neg,
      (boundaryKernel_weighted_monomial_moment ha k).2,term]
    ring
  · intro k _
    exact ((boundaryKernel_weighted_monomial_moment ha k).1.neg).mul_const _

theorem partial_bound {ρ r : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (hr : r ∈ Set.Ioc 0 1) (θ : ℝ) (N : ℕ) :
    ‖ρ * boundaryRadialCosinePartial N (ρ*r) θ‖ ≤ (1-ρ)⁻¹ := by
  have hle := mul_le_of_le_one_right hρ hr.2
  have hpos := mul_nonneg hρ hr.1.le
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg hρ]
  refine (mul_le_of_le_one_left (norm_nonneg _) hρ'.le).trans ?_
  apply (norm_sum_le _ _).trans
  apply le_trans _ (show ∑ k ∈ range N, ρ^k ≤ (1-ρ)⁻¹ from by
    rw [← tsum_geometric_of_lt_one hρ hρ']
    exact (summable_geometric_of_lt_one hρ hρ').sum_le_tsum _ (fun _ _ => by positivity))
  apply sum_le_sum
  intro k _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hpos k)]
  exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
    (pow_le_pow_left₀ hpos hle k)

theorem convergence {a ρ : ℝ} (ha : -1 < a) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (θ : ℝ) :
    Tendsto (fun N => ∑ k ∈ range N, term a ρ θ k) atTop (𝓝 (kernel a ρ θ)) := by
  have hi := (boundaryKernel_radial_moment ha).1
  simp_rw [← moment ha]
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (fun r : ℝ => r ^ a * (1-ρ)⁻¹) _ _ (hi.mul_const _) _
  · exact Eventually.of_forall fun N => by
      have hc : Continuous (fun r : ℝ => ρ * boundaryRadialCosinePartial N (ρ*r) θ) := by
        unfold boundaryRadialCosinePartial
        fun_prop
      simpa only [Pi.neg_apply, uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] using
        (hi.neg.mul_continuousOn hc.continuousOn).1.aestronglyMeasurable
  · apply Eventually.of_forall
    intro N
    apply ae_of_all
    intro r hr
    rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hr
    have hp := Real.rpow_nonneg hr.1.le a
    rw [norm_mul,norm_neg,Real.norm_eq_abs,abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (partial_bound hρ hρ' hr θ N) hp
  · apply ae_of_all
    intro r hr
    rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hr
    exact ((boundaryRadialCosinePartial_tendsto (mul_nonneg hρ hr.1.le)
      ((mul_le_of_le_one_right hρ hr.2).trans_lt hρ') θ).const_mul ρ).const_mul _

def weight (c t : ℝ) : ℝ :=
  (radialW t - c + Real.sqrt (1-c^2)) / (2*Real.sqrt (1-c^2))

theorem split_mode {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (t θ : ℝ) (k : ℕ) :
    boundaryPoleCoefficient c (k+1) t * Real.cos (((k+1 : ℕ) : ℝ)*θ) =
      weight c t * term (c-Real.sqrt (1-c^2)) (Real.exp (-(t-Real.artanh c))) θ k +
      (1-weight c t) * term (c+Real.sqrt (1-c^2)) (Real.exp (-(t-Real.artanh c))) θ k := by
  have hs := Real.sqrt_pos.mpr (show 0 < 1-c^2 by nlinarith)
  have hi := boundaryShiftKernel_indices hc hc1
  have hn : 1 ≤ ((k+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hm : 0 < ((k+1 : ℕ) : ℝ)+(c-Real.sqrt (1-c^2)) := by linarith [hi.1]
  have hp : 0 < ((k+1 : ℕ) : ℝ)+(c+Real.sqrt (1-c^2)) := by linarith [hi.2]
  have hN : greenModeNu c (k+1) = (((k+1 : ℕ) : ℝ)+(c-Real.sqrt (1-c^2))) *
      (((k+1 : ℕ) : ℝ)+(c+Real.sqrt (1-c^2))) := by
    unfold greenModeNu criticality
    nlinarith [Real.sq_sqrt (show 0 ≤ 1-c^2 by nlinarith)]
  unfold boundaryPoleCoefficient term weight
  rw [greenDecayingMode_formula,hN,← Real.exp_nat_mul, mul_neg, neg_mul]
  field_simp
  ring

def field (c t θ : ℝ) : ℝ :=
  let ρ := Real.exp (-(t-Real.artanh c))
  radialW t / (2*criticality c) +
    (weight c t * kernel (c-Real.sqrt (1-c^2)) ρ θ +
      (1-weight c t) * kernel (c+Real.sqrt (1-c^2)) ρ θ)

theorem field_eq {c t : ℝ} (hc : 0 < c) (hc1 : c < 1) (ht : Real.artanh c < t)
    (v : AddCircle (2*Real.pi)) (θ : ℝ) :
    field c t θ = boundaryCylinderPolePullback c v t θ := by
  have hi := boundaryShiftKernel_indices hc hc1
  let ρ := Real.exp (-(t-Real.artanh c))
  have hr : ρ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h := (tendsto_const_nhds (x := radialW t / (2*criticality c))).add
    (((convergence hi.1 (Real.exp_pos _).le hr θ).const_mul (weight c t)).add
      ((convergence hi.2 (Real.exp_pos _).le hr θ).const_mul (1-weight c t)))
  apply tendsto_nhds_unique _ (boundaryPolePartialSum_tendsto_actual hc hc1 v ht θ)
  apply h.congr'
  apply Eventually.of_forall
  intro N
  simp only [boundaryPolePartialSum,split_mode hc hc1, sum_add_distrib, mul_sum]

/-- The same integral represents the native field on the closed cylinder,
with the angular pole excluded only on the boundary. -/
theorem closed_eq {c t θ : ℝ} (hc : 0 < c) (hc1 : c < 1) (ht : Real.artanh c ≤ t)
    (hθ : t = Real.artanh c → θ ∈ Set.Ioo (0:ℝ) (2*Real.pi))
    (v : AddCircle (2*Real.pi)) :
    field c t θ = boundaryCylinderPolePullback c v t θ := by
  rcases ht.eq_or_lt with he | he
  · subst t
    have hi := boundaryShiftKernel_indices hc hc1
    have hw : weight c (Real.artanh c) = 1/2 := by
      have hs := Real.sqrt_pos.mpr (show 0 < 1-c^2 by nlinarith)
      rw [weight,radialW_boundary hc hc1,sub_self,zero_add]
      field_simp
    have ha := hθ rfl
    rw [boundaryCylinderPolePullback,dite_eq_left le_rfl]
    change _ = boundaryCylinderPoleFieldExtension c v
      (boundaryCylinderPoint c (v+(θ : AddCircle (2*Real.pi))))
    rw [boundaryCylinderPoleFieldExtension_positive_chart hc hc1 ha v]
    simp only [field,sub_self,neg_zero,Real.exp_zero,hw,radialW_boundary hc hc1,
      trace hi.1 ha.1 ha.2, trace hi.2 ha.1 ha.2,boundaryArticleKernel]
    ring
  · exact field_eq hc hc1 he v θ


