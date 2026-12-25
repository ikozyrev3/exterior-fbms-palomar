module

public import SteklovLean.Realization.Finite.GraphHeightNormalLimits

@[expose] public section

/-! Actual sign-independent orthogonal normal-line projections. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- For a unit vector this is the actual orthogonal projection onto its line. -/
def normalLineProjection (n : ExteriorAmbient) : ExteriorAmbient →L[ℝ] ExteriorAmbient :=
  (innerSL ℝ n).smulRight n

theorem normalLineProjection_apply (n v : ExteriorAmbient) :
    normalLineProjection n v = inner ℝ n v • n := rfl


theorem normalLineProjection_orthogonal {n : ExteriorAmbient} (hn : ‖n‖ = 1)
    (v : ExteriorAmbient) : inner ℝ n (v - normalLineProjection n v) = 0 := by
  simp [normalLineProjection_apply, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq, hn]


/-- The actual sign-independent projection onto the plane perpendicular
to a unit normal. Its range and action are proved below. -/
def tangentPlaneProjection (n : ExteriorAmbient) : ExteriorAmbient →L[ℝ] ExteriorAmbient :=
  ContinuousLinearMap.id ℝ ExteriorAmbient - normalLineProjection n

theorem tangentPlaneProjection_range {n : ExteriorAmbient} (hn : ‖n‖ = 1) :
    Set.range (tangentPlaneProjection n) = {v | inner ℝ n v = 0} := by
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    exact normalLineProjection_orthogonal hn x
  · intro hv
    change inner ℝ n v = 0 at hv
    refine ⟨v, ?_⟩
    simp [tangentPlaneProjection, normalLineProjection_apply, hv]


/-- EXACT equality with the full actual graph tangent space, not merely
inclusion of two chosen tangent vectors in a candidate plane. -/
theorem heightGraphDifferential_range (D : ℂ →L[ℝ] ℝ) :
    Set.range (heightGraphDifferential D) = {w | inner ℝ (heightGraphUnitNormal D) w = 0} := by
  ext w
  constructor
  · rintro ⟨v,rfl⟩
    simp [heightGraphUnitNormal, inner_smul_left, heightGraphNormal_orthogonal]
  · intro hw
    change inner ℝ (heightGraphUnitNormal D) w = 0 at hw
    have hm : ‖heightGraphNormal D‖⁻¹ * inner ℝ (heightGraphNormal D) w = 0 := by
      simpa [heightGraphUnitNormal, inner_smul_left] using hw
    have hr : inner ℝ (heightGraphNormal D) w = 0 :=
      (mul_eq_zero.mp hm).resolve_left (inv_ne_zero
        (norm_ne_zero_iff.mpr (heightGraphNormal_ne_zero D)))
    have hxyz : (-D 1) * w 0 + (-D Complex.I) * w 1 + w 2 = 0 := by
      simpa [heightGraphNormal, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_succ, add_assoc, mul_comm] using hr
    have hv : (⟨w 0,w 1⟩ : ℂ) = w 0 • (1 : ℂ) + w 1 • Complex.I := by
      apply Complex.ext <;> simp
    have hD : D (⟨w 0,w 1⟩ : ℂ) = w 0 * D 1 + w 1 * D Complex.I := by
      rw [hv]
      simp only [map_add, map_smul, smul_eq_mul]
    refine ⟨⟨w 0,w 1⟩, ?_⟩
    rw [heightGraphDifferential_apply]
    ext i
    fin_cases i
    · rfl
    · rfl
    · change D (⟨w 0,w 1⟩ : ℂ) = w 2
      rw [hD]
      nlinarith

/-- The physical projection range is EXACTLY the ACTUAL original rigid
parametrization derivative range on its original exterior domain. -/
theorem RegularGraphEndPresentation.tangentPlaneProjection_range_eq_rigid_derivative
    {M : Type*} [TopologicalSpace M] {X : M → ExteriorAmbient}
    (G : RegularGraphEndPresentation X) {z : ℂ} (hz : G.radius < ‖z‖) :
    Set.range (tangentPlaneProjection (G.physicalGraphUnitNormal z)) =
      Set.range (fderiv ℝ (fun w ↦ G.frame.symm (horizontalEndGraphPoint G.height w)) z) := by
  have hd := (G.height_smooth.contDiffAt
    ((isOpen_lt continuous_const continuous_norm).mem_nhds hz)).differentiableAt (by simp)
  rw [tangentPlaneProjection_range (G.physicalGraphUnitNormal_unit z),
    (rigidHeightGraph_hasFDerivAt G.frame hd).fderiv]
  ext w
  constructor
  · intro hw
    change inner ℝ (G.physicalGraphUnitNormal z) w = 0 at hw
    have hh : inner ℝ (heightGraphUnitNormal (fderiv ℝ G.height z))
        (G.frame.linearIsometryEquiv w) = 0 := by
      have he := G.frame.symm.linearIsometryEquiv.inner_map_map
        (heightGraphUnitNormal (fderiv ℝ G.height z)) (G.frame.linearIsometryEquiv w)
      have hsym : G.frame.symm.linearIsometryEquiv = G.frame.linearIsometryEquiv.symm := rfl
      have heq : inner ℝ (heightGraphUnitNormal (fderiv ℝ G.height z))
          (G.frame.linearIsometryEquiv w) = inner ℝ (G.physicalGraphUnitNormal z) w := by
        simpa [hsym, RegularGraphEndPresentation.physicalGraphUnitNormal] using he.symm
      exact heq.trans hw
    obtain ⟨v,hv⟩ := (heightGraphDifferential_range (fderiv ℝ G.height z)).symm.subset hh
    refine ⟨v, ?_⟩
    change G.frame.symm.linearIsometryEquiv (heightGraphDifferential (fderiv ℝ G.height z) v) = w
    rw [hv]
    change G.frame.linearIsometryEquiv.symm (G.frame.linearIsometryEquiv w) = w
    simp
  · rintro ⟨v,rfl⟩
    change inner ℝ (G.physicalGraphUnitNormal z)
      (G.frame.symm.linearIsometryEquiv (heightGraphDifferential (fderiv ℝ G.height z) v)) = 0
    rw [RegularGraphEndPresentation.physicalGraphUnitNormal,
      G.frame.symm.linearIsometryEquiv.inner_map_map]
    simp [heightGraphUnitNormal, inner_smul_left, heightGraphNormal_orthogonal]


end SteklovLean.Realization.Finite


