module

public import SteklovLean.Realization.Finite.PhysicalRadiusProjection

@[expose] public section

/-! Uniform local geometry of the actual projected pole radius. -/

noncomputable section
open Set Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- Compact-uniform continuity near a zero section, specialized to two real
jet coordinates. -/
theorem exists_uniform_jet_radius_of_compact_parameter_set_local
    {P V : Type*} [PseudoMetricSpace P] [PseudoMetricSpace V]
    (K : Set P) (hK : IsCompact K) (R ε : ℝ) (hR : 0 < R) (hε : 0 < ε)
    (f : (P × ℝ) × ℝ → V) (base : P → V)
    (hf : ContinuousOn f ((K ×ˢ Metric.closedBall (0 : ℝ) R) ×ˢ
      Metric.closedBall (0 : ℝ) R))
    (hzero : ∀ p ∈ K, f ((p, 0), 0) = base p) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ R ∧ ∀ p ∈ K, ∀ t a,
      |t| < δ → |a| < δ → dist (f ((p, t), a)) (base p) < ε := by
  let D : Set ((P × ℝ) × ℝ) :=
    (K ×ˢ Metric.closedBall (0 : ℝ) R) ×ˢ Metric.closedBall (0 : ℝ) R
  have hD : IsCompact D :=
    (hK.prod (isCompact_closedBall (0 : ℝ) R)).prod
      (isCompact_closedBall (0 : ℝ) R)
  have hfUniform : UniformContinuousOn f D := hD.uniformContinuousOn_of_continuous hf
  have hfRestrict : UniformContinuous (fun z : D => f z.1) := by
    rw [uniformContinuousOn_iff_restrict] at hfUniform
    exact hfUniform
  obtain ⟨δ₀, hδ₀, hcontrol⟩ := Metric.uniformContinuous_iff.mp hfRestrict ε hε
  refine ⟨min R δ₀, lt_min hR hδ₀, min_le_left _ _, ?_⟩
  intro p hp t a ht ha
  have htRadius : |t| < δ₀ := lt_of_lt_of_le ht (min_le_right _ _)
  have haRadius : |a| < δ₀ := lt_of_lt_of_le ha (min_le_right _ _)
  have htClosed : t ∈ Metric.closedBall (0 : ℝ) R := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact (le_of_lt ht).trans (min_le_left _ _)
  have haClosed : a ∈ Metric.closedBall (0 : ℝ) R := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact (le_of_lt ha).trans (min_le_left _ _)
  have hzeroClosed : (0 : ℝ) ∈ Metric.closedBall (0 : ℝ) R := by
    rw [Metric.mem_closedBall, dist_self]
    exact hR.le
  let z : D := ⟨((p, t), a), ⟨⟨hp, htClosed⟩, haClosed⟩⟩
  let z₀ : D := ⟨((p, 0), 0), ⟨⟨hp, hzeroClosed⟩, hzeroClosed⟩⟩
  have hdist : dist z z₀ = max |t| |a| := by
    change max (dist (p, t) (p, 0)) (dist a (0 : ℝ)) = max |t| |a|
    simp [dist_prod_same_left]
  have hdistRadius : dist z z₀ < δ₀ := by
    rw [hdist]
    exact max_lt_iff.mpr ⟨htRadius, haRadius⟩
  have hclose := hcontrol hdistRadius
  have hclose' : dist (f ((p, t), a)) (f ((p, 0), 0)) < ε := by
    simpa [D, z, z₀] using hclose
  rw [hzero p hp] at hclose'
  exact hclose'

/-- The normalized tangent projection, reparametrized by `v = tanh t`.
The parameter occurs in the compact interval `[-1,1]`; the dependence on
the source height is therefore separated from the displacement variables. -/
def normalizedProjectionFamily (v : ℝ) (h : ℝ × ℝ) : ℝ × ℝ :=
  (v * ((Real.cosh h.1 + v * Real.sinh h.1) * Real.cos h.2 - 1) +
      (1 - v ^ 2) * h.1,
    (Real.cosh h.1 + v * Real.sinh h.1) * Real.sin h.2)

def normalizedProjectionError (v : ℝ) (h : ℝ × ℝ) : ℝ × ℝ :=
  normalizedProjectionFamily v h - h

def normalizedProjectionErrorJoint (z : ℝ × (ℝ × ℝ)) : ℝ × ℝ :=
  normalizedProjectionError z.1 z.2

def normalizedProjectionErrorDerivative (v : ℝ) (h : ℝ × ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  fderiv ℝ (normalizedProjectionError v) h

theorem normalizedProjectionErrorJoint_contDiff :
    ContDiff ℝ ∞ normalizedProjectionErrorJoint := by
  unfold normalizedProjectionErrorJoint normalizedProjectionError normalizedProjectionFamily
  fun_prop

theorem normalizedProjectionError_contDiff (v : ℝ) :
    ContDiff ℝ ∞ (normalizedProjectionError v) := by
  unfold normalizedProjectionError normalizedProjectionFamily
  fun_prop

theorem normalizedProjectionErrorDerivative_eq_joint (v : ℝ) (h : ℝ × ℝ) :
    normalizedProjectionErrorDerivative v h =
      (fderiv ℝ normalizedProjectionErrorJoint (v, h)).comp
        (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) := by
  have hdiff : DifferentiableAt ℝ normalizedProjectionErrorJoint (v, h) :=
    normalizedProjectionErrorJoint_contDiff.contDiffAt.differentiableAt (by norm_num)
  have hcomp := hdiff.hasFDerivAt.comp h (hasFDerivAt_prodMk_right v h)
  change fderiv ℝ (normalizedProjectionError v) h = _
  exact hcomp.fderiv

theorem normalizedProjectionErrorDerivative_continuous :
    Continuous (fun z : ℝ × (ℝ × ℝ) =>
      normalizedProjectionErrorDerivative z.1 z.2) := by
  have hjoint := normalizedProjectionErrorJoint_contDiff.continuous_fderiv (by norm_num)
  have hcomp : Continuous (fun z : ℝ × (ℝ × ℝ) =>
      (fderiv ℝ normalizedProjectionErrorJoint z).comp
        (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) := by
    exact hjoint.clm_comp continuous_const
  exact hcomp.congr fun z => (normalizedProjectionErrorDerivative_eq_joint z.1 z.2).symm

theorem normalizedProjectionFamily_hasFDerivAt_zero (v : ℝ) :
    HasFDerivAt (normalizedProjectionFamily v)
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (0, 0) := by
  have hT := hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), (0 : ℝ)))
  have hA := hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : ℝ), (0 : ℝ)))
  have hC := hT.cosh.add (hT.sinh.const_mul v)
  have h1 := (((hC.mul hA.cos).sub_const 1).const_mul v).add
    (hT.const_mul (1 - v ^ 2))
  have h2 := hC.mul hA.sin
  have hh := h1.prodMk h2
  convert hh using 1 <;> first | rfl |
    (apply ContinuousLinearMap.ext
     intro y
     apply Prod.ext <;> simp [ContinuousLinearMap.prod_apply]
     ring)

theorem normalizedProjectionErrorDerivative_zero (v : ℝ) :
    normalizedProjectionErrorDerivative v (0, 0) = 0 := by
  have hFamDiff : DifferentiableAt ℝ (normalizedProjectionFamily v) (0, 0) :=
    (normalizedProjectionFamily_hasFDerivAt_zero v).differentiableAt
  change fderiv ℝ (normalizedProjectionFamily v - id) (0, 0) = 0
  rw [fderiv_sub hFamDiff differentiableAt_id,
    (normalizedProjectionFamily_hasFDerivAt_zero v).fderiv, fderiv_id]
  simp

theorem normalizedProjectionErrorDerivative_on_compact_continuous :
    Continuous (fun z : (ℝ × ℝ) × ℝ =>
      normalizedProjectionErrorDerivative z.1.1 (z.1.2, z.2)) := by
  have hmap : Continuous (fun z : (ℝ × ℝ) × ℝ => (z.1.1, (z.1.2, z.2))) := by
    exact (continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  exact normalizedProjectionErrorDerivative_continuous.comp hmap

theorem normalizedProjectionErrorDerivative_uniform_small :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ v ∈ Set.Icc (-1 : ℝ) 1, ∀ h : ℝ × ℝ,
      |h.1| < ρ → |h.2| < ρ →
        ‖normalizedProjectionErrorDerivative v h‖ < (1 / 2 : ℝ) := by
  have hK : IsCompact (Set.Icc (-1 : ℝ) 1) := isCompact_Icc
  obtain ⟨ρ, hρ, hρ1, hclose⟩ :=
    exists_uniform_jet_radius_of_compact_parameter_set_local
      (Set.Icc (-1 : ℝ) 1) hK 1 (1 / 2 : ℝ) (by norm_num) (by norm_num)
      (fun z : (ℝ × ℝ) × ℝ =>
        normalizedProjectionErrorDerivative z.1.1 (z.1.2, z.2))
      (fun _ => (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)))
      normalizedProjectionErrorDerivative_on_compact_continuous.continuousOn
      (by
        intro v hv
        exact normalizedProjectionErrorDerivative_zero v)
  refine ⟨ρ, hρ, hρ1, ?_⟩
  intro v hv h hx hy
  have hdist := hclose v hv h.1 h.2 hx hy
  simpa [dist_eq_norm] using hdist

theorem normalizedProjectionFamily_eq_original (t : ℝ) (h : ℝ × ℝ) :
    normalizedProjectionFamily (Real.tanh t) h =
      physicalRadiusNormalizedCoordinates t h := by
  have hw : Real.tanh t ^ 2 + 1 / Real.cosh t ^ 2 = 1 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    nlinarith [Real.cosh_sq_sub_sinh_sq t]
  have hcoef : 1 - Real.tanh t ^ 2 = 1 / Real.cosh t ^ 2 := by
    linarith
  ext <;> simp [normalizedProjectionFamily, physicalRadiusNormalizedCoordinates,
    hcoef, div_eq_mul_inv, mul_comm]

/-- A single first-order error radius works for the full annulus family.
The radius is independent of the source height: the normalized family only
depends on that height through `tanh t ∈ [-1,1]`. -/
theorem exists_uniform_physicalRadiusNormalizedCoordinates_error_bound :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ t : ℝ, ∀ h : ℝ × ℝ,
      ‖h‖ < δ →
        ‖physicalRadiusNormalizedCoordinates t h - h‖ ≤ (1 / 2 : ℝ) * ‖h‖ := by
  obtain ⟨ρ, hρ, hρ1, hderiv⟩ := normalizedProjectionErrorDerivative_uniform_small
  refine ⟨ρ / 2, by positivity, by linarith, ?_⟩
  intro t h hh
  let v := Real.tanh t
  have hv : v ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨le_of_lt (by simpa [v] using Real.neg_one_lt_tanh t),
      le_of_lt (by simpa [v] using Real.tanh_lt_one t)⟩
  have hnorm : ‖h‖ = max |h.1| |h.2| := by simp [Prod.norm_def]
  have hcoords : |h.1| < ρ ∧ |h.2| < ρ := by
    rw [hnorm] at hh
    constructor
    · exact (le_max_left _ _).trans_lt (by linarith)
    · exact (le_max_right _ _).trans_lt (by linarith)
  let s : Set (ℝ × ℝ) := Metric.closedBall (0 : ℝ × ℝ) (ρ / 2)
  have hconv : Convex ℝ s := convex_closedBall _ _
  have hzero : (0 : ℝ × ℝ) ∈ s := by
    rw [Metric.mem_closedBall, dist_self]
    positivity
  have hhmem : h ∈ s := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hh.le
  have hderivBound : ∀ z ∈ s,
      ‖fderiv ℝ (normalizedProjectionError v) z‖ ≤ (1 / 2 : ℝ) := by
    intro z hz
    have hznorm : ‖z‖ ≤ ρ / 2 := by
      simpa [s, Metric.mem_closedBall, dist_zero_right] using hz
    have hznorm' : ‖z‖ = max |z.1| |z.2| := by simp [Prod.norm_def]
    have hzcoords : |z.1| < ρ ∧ |z.2| < ρ := by
      rw [hznorm'] at hznorm
      constructor
      · exact (le_max_left _ _).trans_lt (by linarith)
      · exact (le_max_right _ _).trans_lt (by linarith)
    have hsmall := hderiv v hv z hzcoords.1 hzcoords.2
    simpa [normalizedProjectionErrorDerivative] using hsmall.le
  have hmvt := hconv.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (normalizedProjectionError_contDiff v).contDiffAt.differentiableAt (by norm_num))
    hderivBound hzero hhmem
  have hE0 : normalizedProjectionError v (0 : ℝ × ℝ) = 0 := by
    simp [normalizedProjectionError, normalizedProjectionFamily]
  have hmvt' : ‖normalizedProjectionError v h‖ ≤ (1 / 2 : ℝ) * ‖h‖ := by
    rw [hE0] at hmvt
    simpa using hmvt
  rw [← normalizedProjectionFamily_eq_original t h]
  simpa [normalizedProjectionError, v] using hmvt'

/-- Uniform comparability of the true normalized projected coordinates with
the source product norm, on one ball valid for every annulus source height. -/
theorem exists_uniform_physicalRadiusNormalizedCoordinates_norm_bounds :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ t : ℝ, ∀ h : ℝ × ℝ, ‖h‖ < δ →
      (1 / 2 : ℝ) * ‖h‖ ≤ ‖physicalRadiusNormalizedCoordinates t h‖ ∧
        ‖physicalRadiusNormalizedCoordinates t h‖ ≤ (3 / 2 : ℝ) * ‖h‖ := by
  obtain ⟨δ, hδ, hδ1, herr⟩ := exists_uniform_physicalRadiusNormalizedCoordinates_error_bound
  refine ⟨δ, hδ, hδ1, ?_⟩
  intro t h hh
  have hL := norm_le_norm_sub_add h (physicalRadiusNormalizedCoordinates t h)
  rw [norm_sub_rev] at hL
  have hR := norm_le_norm_sub_add (physicalRadiusNormalizedCoordinates t h) h
  constructor <;> linarith [herr t h hh]


end SteklovLean.Realization.Finite


