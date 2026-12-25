module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Homotopy.Lifting
public import SteklovLean.Realization.Flux.CoreAssembly

@[expose] public section

/-! **The frames of the bridges preserve the orientation**: `fullFrame` and `halfFrame` map the vector product to the vector product. So the unit normal of a core placed by a frame is the image of the unit normal of the core, with the sign `+1` (`unitCross_fullFrame`, `unitCross_halfFrame`). -/
noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Steklov.Realization.Analytic
open SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary
local notation "E3" => ExteriorAmbient
local notation "Pl" => ℝ × ℝ
local notation "e" i => (EuclideanSpace.single (i : Fin 3) (1 : ℝ) : E3)

/-- The plane spanned by the first two axes. -/
def axesPlane : Pl →L[ℝ] E3 := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (e 0) + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (e 1)

/-- A frame which maps `e₀ × e₁` correctly preserves the orientation. -/
theorem unitCross_of_axes (L : E3 ≃ₗᵢ[ℝ] E3) (h : articleAmbientCross (L (e 0)) (L (e 1)) = L (e 2)) (D D' : Pl →L[ℝ] E3) (hD : ∀ v, D' v = L (D v)) : unitCross D' = L (unitCross D) := by
  obtain ⟨s, -, hs⟩ := crossOf_place L
  have c0 : crossOf axesPlane = e 2 := by
    have a : axesPlane (1, 0) = e 0 := by simp [axesPlane]
    have b : axesPlane (0, 1) = e 1 := by simp [axesPlane]
    rw [crossOf, a, b]
    ext i
    fin_cases i <;> simp [articleAmbientCross, crossProduct]
  let D₁ : Pl →L[ℝ] E3 := (L.toContinuousLinearEquiv : E3 →L[ℝ] E3).comp axesPlane
  have k := (hs axesPlane D₁ fun _ => rfl).1
  have c1 : crossOf D₁ = L (e 2) := by
    have a : D₁ (1, 0) = L (e 0) := by simp [D₁, axesPlane]
    have b : D₁ (0, 1) = L (e 1) := by simp [D₁, axesPlane]
    rw [crossOf, a, b, h]
  rw [c0, c1] at k
  have n0 : L (e 2) ≠ 0 := by
    rw [ne_eq, LinearIsometryEquiv.map_eq_zero_iff]
    intro z
    have := congrArg norm z
    simp at this
  have s1 : s = 1 := by
    refine (smul_left_injective ℝ n0 ?_).symm
    change (1 : ℝ) • _ = s • _
    rw [one_smul]; exact k
  rw [(hs D D' hD).2, s1, one_smul]

theorem unitCross_fullFrame {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (t θ : ℝ) (D D' : Pl →L[ℝ] E3) (hD : ∀ v, D' v = fullFrame hc hc1 t θ (D v)) : unitCross D' = fullFrame hc hc1 t θ (unitCross D) := by
  refine unitCross_of_axes _ ?_ D D' hD
  have r0 := (annulusRadius_pos hc hc1 t).ne'
  have n0 := (neckScale_pos hc hc1).ne'
  have c0 := (Real.cosh_pos t).ne'
  have f (X : E3) : fullFrame hc hc1 t θ X = fullAxes c t θ X := rfl
  have a0 : fullFrame hc hc1 t θ (e 0) = (annulusRadius c t)⁻¹ • annulusTimeVector c t θ := by rw [f]; simp [fullAxes]
  have a1 : fullFrame hc hc1 t θ (e 1) = (annulusRadius c t)⁻¹ • annulusAngleVector c t θ := by rw [f]; simp [fullAxes]
  have a2 : fullFrame hc hc1 t θ (e 2) = annulusNormal t θ := by rw [f]; simp [fullAxes]
  rw [a0, a1, a2]
  have R0 : annulusRadius c t = neckScale c * Real.cosh t := rfl
  have sc := Real.sin_sq_add_cos_sq θ
  ext i
  fin_cases i
  · simp [articleAmbientCross, crossProduct, annulusTimeVector, annulusAngleVector, annulusNormal, R0]
    field_simp
  · simp [articleAmbientCross, crossProduct, annulusTimeVector, annulusAngleVector, annulusNormal, R0]
    field_simp
  · simp [articleAmbientCross, crossProduct, annulusTimeVector, annulusAngleVector, annulusNormal, R0, Real.tanh_eq_sinh_div_cosh]
    field_simp
    linear_combination Real.sinh t * sc

theorem unitCross_halfFrame (c : ℝ) (θ : Real.Angle) (D D' : Pl →L[ℝ] E3) (hD : ∀ v, D' v = halfFrame c θ (D v)) : unitCross D' = halfFrame c θ (unitCross D) := by
  refine unitCross_of_axes _ ?_ D D' hD
  let m := articleAnnulusBoundaryChartDisplacement c
  obtain ⟨i0, i1, i2⟩ := articleHalfRecenteringQTranspose_inverse_on_columns m 0
  have f (Y X : E3) (h : articleHalfRecenteringQTranspose m 0 Y = X) : halfFrame c θ X = articleAnnulusAzimuthRotation (θ.toReal : Real.Angle) Y := by
    have k : (articleHalfRecenteringQTransposeLinearIsometryEquiv m 0).symm X = Y := by
      rw [LinearIsometryEquiv.symm_apply_eq]; exact h.symm
    change articleAnnulusAzimuthRotation _ ((articleHalfRecenteringQTransposeLinearIsometryEquiv m 0).symm X) = _
    rw [k]
  rw [f _ _ i0, f _ _ i1, f _ _ i2]
  obtain ⟨x0, x1, x2, y0, y1, y2, z0, z1, z2⟩ := articleHalfRecenteringQColumn_coordinates m 0
  have sc : Real.Angle.sin (θ.toReal : Real.Angle) ^ 2 + Real.Angle.cos (θ.toReal : Real.Angle) ^ 2 = 1 := by
    rw [Real.Angle.sin_coe, Real.Angle.cos_coe]; exact Real.sin_sq_add_cos_sq _
  ext i
  fin_cases i
  · simp [articleAmbientCross, crossProduct, articleAnnulusAzimuthRotation, x0, x1, x2, y0, y1, y2, z0, z1, z2]
    try ring_nf
  · simp [articleAmbientCross, crossProduct, articleAnnulusAzimuthRotation, x0, x1, x2, y0, y1, y2, z0, z1, z2]
    try ring_nf
  · simp [articleAmbientCross, crossProduct, articleAnnulusAzimuthRotation, x0, x1, x2, y0, y1, y2, z0, z1, z2]
    rw [Real.Angle.coe_toReal] at sc
    linear_combination articleHalfRecenteringCandidateFirst m * sc


end Steklov.Realization.Analytic
