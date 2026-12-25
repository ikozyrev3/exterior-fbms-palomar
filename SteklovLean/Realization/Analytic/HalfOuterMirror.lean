module

public import SteklovLean.Realization.Analytic.FullOuterMirror

@[expose] public section

/-! **The outer heights at the half centres `j` and `-j` are reflected**, for a symmetric doubling with full centres (`collar_outerData_mirror`). The reflection of space carries the frame at the angle `θ`, read after `y ↦ -y`, to the frame at `-θ`, and the sheets to themselves. -/
noncomputable section
open Set Filter Topology Function
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.ForceBallField SteklovLean.FraserSargentProperEmbedding
namespace Steklov.Realization.Analytic
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E3" => ExteriorAmbient
local notation "Pl" => ℝ × ℝ
local notation "flp" => SteklovLean.Realization.Flux.flip
local notation "Mir" => SteklovLean.Realization.Flux.mirror
local notation "Circ" => AddCircle (2 * Real.pi)

/-- The reflection `(x, y, z) ↦ (x, -y, z)` as an isometry. -/
def mirrorEquiv : E3 ≃ₗᵢ[ℝ] E3 where
  toFun := Mir
  invFun := Mir
  left_inv := SteklovLean.Realization.Flux.mirror_mirror
  right_inv := SteklovLean.Realization.Flux.mirror_mirror
  map_add' u v := by simpa using SteklovLean.Realization.Flux.mirror_linear 1 1 u v
  map_smul' a v := SteklovLean.Realization.Flux.mirror_smul a v
  norm_map' := SteklovLean.Realization.Flux.mirror_norm


/-- **The frames at the angles `θ` and `-θ`.** -/
theorem halfFrame_reflected (c : ℝ) (θ : Real.Angle) (Y : E3) : halfFrame c (-θ) (Mir Y) = Mir (halfFrame c θ Y) := by
  have key (ψ : Real.Angle) (Z : E3) : halfFrame c ψ Z = articleAnnulusAzimuthRotation ψ ((articleHalfRecenteringQTransposeLinearIsometryEquiv (articleAnnulusBoundaryChartDisplacement c) 0).symm Z) := by
    conv_rhs => rw [← Real.Angle.coe_toReal ψ]
    rfl
  have m : (articleHalfRecenteringQTransposeLinearIsometryEquiv (articleAnnulusBoundaryChartDisplacement c) 0).symm (Mir Y) = Mir ((articleHalfRecenteringQTransposeLinearIsometryEquiv (articleAnnulusBoundaryChartDisplacement c) 0).symm Y) := by
    rw [SteklovLean.Realization.Flux.frame_columns, SteklovLean.Realization.Flux.frame_columns]
    ext i
    fin_cases i <;> simp [SteklovLean.Realization.Flux.mirror, SteklovLean.Realization.Flux.vec3, articleHalfRecenteringQColumn0, articleHalfRecenteringQColumn1, articleHalfRecenteringQColumn2, articleHalfRecenteringQMeridian, sphereChartXAxis]
  rw [key, key, m]
  generalize (articleHalfRecenteringQTransposeLinearIsometryEquiv (articleAnnulusBoundaryChartDisplacement c) 0).symm Y = Z
  ext i
  fin_cases i <;> simp [articleAnnulusAzimuthRotation, SteklovLean.Realization.Flux.mirror, SteklovLean.Realization.Flux.vec3, Real.Angle.cos_neg, Real.Angle.sin_neg] <;> ring

theorem rimFrame_reflected (c : ℝ) (θ : Real.Angle) (Z : E3) : rimFrame c (-θ) (Mir Z) = Mir (rimFrame c θ Z) := by
  rw [halfFrame_symm, halfFrame_symm, LinearIsometryEquiv.symm_apply_eq, halfFrame_reflected, LinearIsometryEquiv.apply_symm_apply]

theorem collarCoord_reflected (c : ℝ) (θ : Real.Angle) (Z : E3) : collarCoord c (-θ) (Mir Z) = flp (collarCoord c θ Z) ∧ rimHeight c (-θ) (Mir Z) = rimHeight c θ Z := by
  unfold collarCoord rimHeight
  rw [rimFrame_reflected, SteklovLean.Realization.Flux.mirror_inverse]
  exact ⟨rfl, rfl⟩

theorem centreDistance_reflected {c : ℝ} (p q : HalfCylinder (Real.artanh c)) : centreDistance (cylinderAngularReflection p) (cylinderAngularReflection q) = centreDistance p q := by
  unfold centreDistance
  rw [position_reflected, position_reflected, mirror_norm_sub]

/-- Isometries map auxiliary geodesics to auxiliary geodesics. -/
theorem expEndpoint_reflected {p N q : E3} {h : ℝ} (H : AnnulusGraph.ExpEndpoint p N h q) : AnnulusGraph.ExpEndpoint (Mir p) (Mir N) h (Mir q) := by
  let S := mirrorEquiv
  let P : (E3 × E3) →L[ℝ] (E3 × E3) := (S.toContinuousLinearEquiv : E3 →L[ℝ] E3).prodMap (S.toContinuousLinearEquiv : E3 →L[ℝ] E3)
  have Pa (w : E3 × E3) : P w = (S w.1, S w.2) := rfl
  obtain ⟨g, g0, hg, rfl⟩ := H
  refine ⟨fun t => P (g t), ?_, fun t ht => ?_, rfl⟩
  · change P (g 0) = _
    rw [g0]
    refine Prod.ext rfl ?_
    change S (AnnulusGraph.velocity p N h) = AnnulusGraph.velocity (S p) (S N) h
    rw [AnnulusGraph.velocity_eq, AnnulusGraph.velocity_eq, map_smul]
  · refine (P.hasFDerivAt.comp_hasDerivAt t (hg t ht)).congr_deriv ?_
    change P (articleSectionTwoAuxiliaryAmbientGeodesicSpray (g t)) = articleSectionTwoAuxiliaryAmbientGeodesicSpray (P (g t))
    generalize g t = w
    refine Prod.ext rfl ?_
    simp only [articleSectionTwoAuxiliaryAmbientGeodesicSpray, Pa, S.norm_map, S.inner_map_map, map_smul, map_sub]

/-- The sheet at the reflected point, if the height is small against the distance from the origin. -/
theorem outerSheet_reflected_relative : ∃ ε : ℝ, 0 < ε ∧ ∀ {c : ℝ} {v : HalfCylinder (Real.artanh c) → ℝ} {q : HalfCylinder (Real.artanh c)}, v (cylinderAngularReflection q) = v q → 1 ≤ ‖annulusCylinderPosition c q‖ → |v q| ≤ ε * ‖annulusCylinderPosition c q‖ →
    outerSheet c v (cylinderAngularReflection q) = Mir (outerSheet c v q) := by
  obtain ⟨ε, hε, H⟩ := endpoint_relative
  refine ⟨ε, hε, fun {c v q} hv h1 h3 => ?_⟩
  have n1 (q : HalfCylinder (Real.artanh c)) : ‖articleAnnulusCylinderNormal c q‖ = 1 := by
    have := articleAnnulusCylinderNormal_unit c q
    rw [real_inner_self_eq_norm_sq] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  have e (q : HalfCylinder (Real.artanh c)) : outerSheet c v q = AnnulusGraph.endpoint ((annulusCylinderPosition c q, articleAnnulusCylinderNormal c q), v q) := rfl
  have E := (H _ _ _ h1 (n1 q) h3).2.1
  have np : ‖annulusCylinderPosition c (cylinderAngularReflection q)‖ = ‖annulusCylinderPosition c q‖ := by rw [position_reflected, SteklovLean.Realization.Flux.mirror_norm]
  have E' := (H (annulusCylinderPosition c (cylinderAngularReflection q)) (articleAnnulusCylinderNormal c (cylinderAngularReflection q)) (v q) (by rw [np]; exact h1) (n1 _) (by rw [np]; exact h3)).2.1
  rw [e, hv, e]
  refine (E' _).mp ?_
  rw [position_reflected, normal_reflected]
  exact expEndpoint_reflected ((E _).mpr rfl)

/-- The sheet of small height at the reflected point. -/
theorem outerSheet_reflected : ∃ ε : ℝ, 0 < ε ∧ ∀ {c : ℝ} {v : HalfCylinder (Real.artanh c) → ℝ} {q : HalfCylinder (Real.artanh c)}, v (cylinderAngularReflection q) = v q → 1 ≤ ‖annulusCylinderPosition c q‖ → |v q| ≤ ε →
    outerSheet c v (cylinderAngularReflection q) = Mir (outerSheet c v q) := by
  obtain ⟨ε, hε, H⟩ := outerSheet_reflected_relative
  exact ⟨ε, hε, fun hv h1 h2 => H hv h1 (h2.trans (le_mul_of_one_le_right hε.le h1))⟩

section
variable {c τ d r : ℝ} {γ b : ℕ} [NeZero γ] [NeZero b] {A : FiniteDoublingData c (ZMod γ) (ZMod b)}

theorem collarPatch_reflected (h : FiniteDoublingDataReflected A) (j : ZMod b) {q : HalfCylinder (Real.artanh c)} (hq : q ∈ collarPatch A τ r (A.boundaryAngle j)) : cylinderAngularReflection q ∈ collarPatch A τ r (A.boundaryAngle (-j)) := by
  refine ⟨⟨fun k => ?_, hq.1.2⟩, ?_⟩
  · match k with
    | .inl k =>
      obtain ⟨k, rfl⟩ := (Equiv.neg (ZMod γ)).surjective k
      change _ ≤ centreDistance (A.fullPole (-k)).val _
      rw [h.2.2.1, centreDistance_reflected]
      exact hq.1.1 (.inl k)
    | .inr k =>
      obtain ⟨k, rfl⟩ := (Equiv.neg (ZMod b)).surjective k
      change _ ≤ centreDistance (boundaryCylinderPoint c (A.boundaryAngle (-k))) _
      have p : boundaryCylinderPoint c (A.boundaryAngle (-k)) = cylinderAngularReflection (boundaryCylinderPoint c (A.boundaryAngle k)) := Prod.ext rfl (h.2.2.2.1 k)
      rw [p, centreDistance_reflected]
      exact hq.1.1 (.inr k)
  · refine lt_of_eq_of_lt ?_ hq.2
    have e : ((cylinderAngularReflection q).2 - A.boundaryAngle (-j) : Circ) = -(q.2 - A.boundaryAngle j) := by
      rw [h.2.2.2.1]
      change -q.2 - -A.boundaryAngle j = _
      abel
    change max |(q.1 : ℝ) - Real.artanh c| |Real.Angle.toReal ((cylinderAngularReflection q).2 - A.boundaryAngle (-j) : Circ)| = max |(q.1 : ℝ) - Real.artanh c| |Real.Angle.toReal (q.2 - A.boundaryAngle j : Circ)|
    rw [e]
    exact congrArg _ (Real.Angle.abs_toReal_neg _)

/-- **The outer heights at the half centres `j` and `-j` are reflected**, if the sheets are mirror images there. -/
theorem collar_outerData_mirror (h : FiniteDoublingDataReflected A) (a : collarAtlas A τ d r) (hu : ∀ i j, ∀ y ∈ BridgeScale.halfAnnulus (Real.sqrt τ),
      outerSheet c (doublingSheets τ d A i) (cylinderAngularReflection (a.source i j y)) = Mir (outerSheet c (doublingSheets τ d A i) (a.source i j y))) (j : ZMod b) (s : ℝ) {y : Pl}
    (hy : y ∈ BridgeScale.halfAnnulus (Real.sqrt τ)) : a.outerData (-j) s (flp y) = a.outerData j s y := by
  have hy' : flp y ∈ BridgeScale.halfAnnulus (Real.sqrt τ) := by
    have e : physicalRadiusFlatDisplacement (flp y) = physicalRadiusFlatDisplacement y := by simp [physicalRadiusFlatDisplacement, SteklovLean.Realization.Flux.flip]
    exact ⟨hy.1, by rw [e]; exact hy.2⟩
  have main (i : Fin 2) : a.height i (-j) (flp y) = a.height i j y := by
    obtain ⟨p1, -, p3⟩ := a.source_spec i j hy
    obtain ⟨q1, -, q3⟩ := a.source_spec i (-j) hy'
    have ang : A.boundaryAngle (-j) = -A.boundaryAngle j := h.2.2.2.1 j
    have co := collarCoord_reflected c (A.boundaryAngle j) (outerSheet c (doublingSheets τ d A i) (a.source i j y))
    have s : a.source i (-j) (flp y) = cylinderAngularReflection (a.source i j y) := by
      refine (a.unique i (-j) hy').unique ⟨q1, q3⟩ ⟨collarPatch_reflected h j p1, ?_⟩
      rw [hu i j y hy, ang]
      exact co.1.trans (congrArg _ p3)
    have t : a.sheet i (-j) (flp y) = Mir (a.sheet i j y) := (congrArg (outerSheet c (doublingSheets τ d A i)) s).trans (hu i j y hy)
    change rimHeight c (A.boundaryAngle (-j)) (a.sheet i (-j) (flp y)) = _
    rw [t, ang]
    exact co.2
  exact main _
end


end Steklov.Realization.Analytic
