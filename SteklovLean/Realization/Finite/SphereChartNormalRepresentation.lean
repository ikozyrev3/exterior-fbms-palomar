module

public import SteklovLean.Realization.Finite.GraphChangeNormalComponents
public import SteklovLean.Realization.Finite.SphereChartGraphFrame
public import SteklovLean.Realization.Finite.SphereChartGraphNormal

@[expose] public section

/-! Representation of actual normals in the conformal graph chart. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped RealInnerProductSpace BigOperators
namespace SteklovLean.Realization.Finite
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Split a raw three-dimensional chart vector into its horizontal and
vertical components. -/
theorem sphereChart_raw_vector_split (z : ExteriorAmbient) :
    ∃ (h : Plane) (k : ℝ), sphereChartHorizontalInclusion h + k • sphereChartVertical = z := by
  refine ⟨WithLp.toLp 2 ![z 0, z 1], z 2, ?_⟩
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [sphereChartHorizontalInclusion, sphereChartVertical,
    EuclideanSpace.single, PiLp.single_apply]

/-- The actual conformal differential is onto wherever the denominator
is positive. -/
theorem sphereChart_fderiv_surjective (Y : ExteriorAmbient)
    (hd : 0 < sphereChartDenom Y) :
    Function.Surjective (fderiv ℝ sphereChart Y) := by
  apply LinearMap.surjective_of_injective (f := (fderiv ℝ sphereChart Y).toLinearMap)
  intro v w hvw
  have hh := sphereChart_fderiv_inner Y (v-w) (v-w) hd.ne'
  have hz : (fderiv ℝ sphereChart Y) (v-w) = 0 := by
    rw [map_sub, show (fderiv ℝ sphereChart Y) v = (fderiv ℝ sphereChart Y) w from hvw,
      sub_self]
  rw [hz, inner_zero_left, real_inner_self_eq_norm_sq] at hh
  have : ‖v-w‖^2 = 0 := (div_eq_zero_iff).mp hh.symm |>.resolve_right (pow_ne_zero _ hd.ne')
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (v-w)]))

/-- Every unit normal with positive vertical orientation to the actual
sphere-chart graph is the canonical normal. The orientation is measured
against the chart vertical direction. -/
theorem sphereChartGraphNormal_unique
    (Y : ExteriorAmbient) (g : Plane) (N : ExteriorAmbient)
    (hd : 0 < sphereChartDenom Y) (hN : ‖N‖ = 1)
    (hpos : 0 ≤ inner ℝ N ((fderiv ℝ sphereChart Y) sphereChartVertical))
    (horth : ∀ w : Plane, inner ℝ N ((fderiv ℝ sphereChart Y)
      (sphereChartHorizontalInclusion w + (inner ℝ g w) • sphereChartVertical)) = 0) :
    N = sphereChartGraphNormal Y sphereChartHorizontalInclusion sphereChartVertical g := by
  obtain ⟨z,hz⟩ := sphereChart_fderiv_surjective Y hd N
  obtain ⟨h,k,hk⟩ := sphereChart_raw_vector_split z
  have hrep : (fderiv ℝ sphereChart Y)
      (sphereChartHorizontalInclusion h + k • sphereChartVertical) = N := by rw [hk,hz]
  have hp : 0 ≤ k := by
    rw [← hrep, sphereChart_fderiv_inner _ _ _ hd.ne'] at hpos
    have heI : inner ℝ (sphereChartHorizontalInclusion h) sphereChartVertical = 0 :=
      sphereChartHorizontalInclusion_orthogonal h
    have hee : inner ℝ sphereChartVertical sphereChartVertical = 1 := by
      rw [real_inner_self_eq_norm_sq, sphereChartVertical_norm]; norm_num
    simp only [inner_add_left, real_inner_smul_left, heI, hee, mul_one, zero_add] at hpos
    exact (div_nonneg_iff.mp hpos).resolve_right
      (by intro hh; exact (not_le_of_gt (sq_pos_of_pos hd)) hh.2) |>.1
  have hh : h = (-k) • g := by
    apply articleGraphChange_normal_horizontal
    intro w
    have ho := horth w
    rw [← hrep, sphereChart_fderiv_inner _ _ _ hd.ne'] at ho
    have heI (u : Plane) : inner ℝ sphereChartVertical (sphereChartHorizontalInclusion u) = 0 := by
      rw [real_inner_comm, sphereChartHorizontalInclusion_orthogonal]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      sphereChartHorizontalInclusion_orthogonal, heI, LinearIsometry.inner_map_map,
      real_inner_self_eq_norm_sq, sphereChartVertical_norm, one_pow, mul_one,
      mul_zero, add_zero, zero_add] at ho
    have ho' := (div_eq_zero_iff.mp ho).resolve_right (pow_ne_zero _ hd.ne')
    simpa only [mul_comm] using ho'
  have hnorm : ‖h‖^2 + k^2 = (sphereChartDenom Y)^2 := by
    have ho := sphereChart_fderiv_inner Y
      (sphereChartHorizontalInclusion h + k • sphereChartVertical)
      (sphereChartHorizontalInclusion h + k • sphereChartVertical) hd.ne'
    rw [hrep, real_inner_self_eq_norm_sq N, hN] at ho
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      sphereChartHorizontalInclusion_orthogonal,
      show inner ℝ sphereChartVertical (sphereChartHorizontalInclusion h) = 0 by
        rw [real_inner_comm, sphereChartHorizontalInclusion_orthogonal],
      real_inner_self_eq_norm_sq, LinearIsometry.norm_map, sphereChartVertical_norm,
      one_pow, mul_one, mul_zero, add_zero, zero_add] at ho
    rw [norm_smul, Real.norm_eq_abs, sphereChartVertical_norm, mul_one, sq_abs] at ho
    field_simp at ho
    nlinarith only [ho]
  have hk : k = sphereChartDenom Y / Real.sqrt (1 + ‖g‖^2) :=
    articleGraphChange_normal_vertical_component g h k _ hd.le hp
      (by
        intro w
        rw [hh, real_inner_smul_left]
        ring) hnorm
  unfold sphereChartGraphNormal
  rw [← hrep]
  congr 1
  rw [hh, hk]
  simp only [map_smul, neg_smul, smul_add, smul_neg]
  simp only [map_neg, map_smul, neg_smul]


end SteklovLean.Realization.Finite


