module

public import SteklovLean.Realization.Analytic.DoublingSheetAway
public import SteklovLean.Realization.Flux.CutFlux
public import SteklovLean.Realization.Nonlinear.ReflectCurvature

@[expose] public section

/-! **The mirror planes of a doubling.** The reflection of space in the vertical plane at the angle `ω / 2` maps the azimuth `θ` to `ω - θ`. It carries the frame of the half centre `θ`, read after `y ↦ -y`, to the frame of the half
centre `ω - θ` (`planeMirror_halfFrame`), and a sheet over the annulus to the sheet with the reflected height (`planeMirror_outerSheet`). If the reflection permutes the half centres with their weights and there are no full centres, then the
sheets of the doubling are invariant (`doublingOuter_mirror`). -/
noncomputable section
open Set Filter Topology Function
open SteklovLean.FraserSargentProperEmbedding (HalfCylinder)
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
namespace Steklov.Realization.Nonlinear
open Analytic
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E3" => ExteriorAmbient
local notation "Mir" => SteklovLean.Realization.Flux.mirror
local notation "Circ" => AddCircle (2 * Real.pi)

/-- The reflection `(x, y, z) ↦ (x, -y, z)` as an isometry. -/
def mirrorIso : E3 ≃ₗᵢ[ℝ] E3 where
  toFun := Mir
  invFun := Mir
  left_inv := SteklovLean.Realization.Flux.mirror_mirror
  right_inv := SteklovLean.Realization.Flux.mirror_mirror
  map_add' u v := by simpa using SteklovLean.Realization.Flux.mirror_linear 1 1 u v
  map_smul' a v := SteklovLean.Realization.Flux.mirror_smul a v
  norm_map' := SteklovLean.Realization.Flux.mirror_norm

theorem mirrorIso_apply (v : E3) : mirrorIso v = Mir v := rfl

/-- **The reflection of space with the azimuth `θ ↦ ω - θ`.** -/
def planeMirror (ω : Real.Angle) : E3 ≃ₗᵢ[ℝ] E3 := mirrorIso.trans (articleAnnulusAzimuthRotationLinearIsometryEquiv ω)

theorem planeMirror_apply (ω : Real.Angle) (X : E3) : planeMirror ω X = WithLp.toLp 2 ![Real.Angle.cos ω * X.ofLp 0 + Real.Angle.sin ω * X.ofLp 1, Real.Angle.sin ω * X.ofLp 0 - Real.Angle.cos ω * X.ofLp 1, X.ofLp 2] := by
  change articleAnnulusAzimuthRotation ω (Mir X) = _
  ext i
  fin_cases i <;> simp [articleAnnulusAzimuthRotation, SteklovLean.Realization.Flux.mirror, SteklovLean.Realization.Flux.vec3] <;> ring

theorem mirrorIso_reversing : Reversing mirrorIso := by
  intro x y
  ext i
  fin_cases i <;> simp [articleAmbientCross, mirrorIso_apply, SteklovLean.Realization.Flux.mirror, SteklovLean.Realization.Flux.vec3, crossProduct] <;> ring

/-- The mirrors reverse the orientation. -/
theorem planeMirror_reversing (ω : Real.Angle) : Reversing (planeMirror ω) := by
  intro x y
  have h := Real.Angle.cos_sq_add_sin_sq ω
  simp only [planeMirror_apply]
  ext i
  fin_cases i
  · simp [articleAmbientCross, crossProduct]; ring
  · simp [articleAmbientCross, crossProduct]; ring
  · simp [articleAmbientCross, crossProduct]; linear_combination (x.ofLp 1 * y.ofLp 0 - x.ofLp 0 * y.ofLp 1) * h

/-- **The frames of two mirrored half centres.** -/
theorem planeMirror_halfFrame (c : ℝ) {ω θ θ' : Real.Angle} (h : θ' = ω - θ) (Y : E3) : halfFrame c θ' (mirrorIso Y) = planeMirror ω (halfFrame c θ Y) := by
  have key (ψ : Real.Angle) (Z : E3) : halfFrame c ψ Z = articleAnnulusAzimuthRotation ψ ((articleHalfRecenteringQTransposeLinearIsometryEquiv (articleAnnulusBoundaryChartDisplacement c) 0).symm Z) := by
    conv_rhs => rw [← Real.Angle.coe_toReal ψ]
    rfl
  have m : (articleHalfRecenteringQTransposeLinearIsometryEquiv (articleAnnulusBoundaryChartDisplacement c) 0).symm (mirrorIso Y) = mirrorIso ((articleHalfRecenteringQTransposeLinearIsometryEquiv (articleAnnulusBoundaryChartDisplacement c) 0).symm Y) := by
    rw [SteklovLean.Realization.Flux.frame_columns, SteklovLean.Realization.Flux.frame_columns]
    ext i
    fin_cases i <;> simp [mirrorIso_apply, SteklovLean.Realization.Flux.mirror, SteklovLean.Realization.Flux.vec3, articleHalfRecenteringQColumn0, articleHalfRecenteringQColumn1, articleHalfRecenteringQColumn2, articleHalfRecenteringQMeridian, sphereChartXAxis]
  rw [key, key, m]
  generalize (articleHalfRecenteringQTransposeLinearIsometryEquiv (articleAnnulusBoundaryChartDisplacement c) 0).symm Y = Z
  rw [planeMirror_apply, h, sub_eq_add_neg]
  have h2 := Real.Angle.cos_sq_add_sin_sq θ
  ext i
  fin_cases i <;> simp [articleAnnulusAzimuthRotation, mirrorIso_apply, SteklovLean.Realization.Flux.mirror, SteklovLean.Realization.Flux.vec3, Real.Angle.cos_add, Real.Angle.sin_add, Real.Angle.cos_neg, Real.Angle.sin_neg] <;> ring

/-! ### The sheets -/

/-- Isometries map auxiliary geodesics to auxiliary geodesics. -/
theorem expEndpoint_map (S : E3 ≃ₗᵢ[ℝ] E3) {p N q : E3} {h : ℝ} (H : AnnulusGraph.ExpEndpoint p N h q) : AnnulusGraph.ExpEndpoint (S p) (S N) h (S q) := by
  obtain ⟨g, g0, hg, rfl⟩ := H
  refine ⟨fun t => phaseMap S (g t), ?_, fun t ht => ?_, rfl⟩
  · change phaseMap S (g 0) = _
    rw [g0]
    refine Prod.ext rfl ?_
    change S (AnnulusGraph.velocity p N h) = AnnulusGraph.velocity (S p) (S N) h
    rw [AnnulusGraph.velocity_eq, AnnulusGraph.velocity_eq, map_smul]
  · refine ((phaseMap S).hasFDerivAt.comp_hasDerivAt t (hg t ht)).congr_deriv ?_
    change phaseMap S (articleSectionTwoAuxiliaryAmbientGeodesicSpray (g t)) = articleSectionTwoAuxiliaryAmbientGeodesicSpray (phaseMap S (g t))
    generalize g t = w
    refine Prod.ext rfl ?_
    simp only [articleSectionTwoAuxiliaryAmbientGeodesicSpray, phaseMap_apply, S.norm_map, S.inner_map_map, map_smul, map_sub]

/-- **The endpoint map commutes with isometries** where the geodesic is unique. -/
theorem endpoint_map (S : E3 ≃ₗᵢ[ℝ] E3) {p N : E3} {h : ℝ} (H : ∀ y, AnnulusGraph.ExpEndpoint p N h y ↔ AnnulusGraph.endpoint ((p, N), h) = y) :
    AnnulusGraph.endpoint ((S p, S N), h) = S (AnnulusGraph.endpoint ((p, N), h)) := by
  have h1 : ∃ q, AnnulusGraph.ExpEndpoint (S p) (S N) h q := ⟨_, expEndpoint_map S ((H _).mpr rfl)⟩
  have h2 : AnnulusGraph.endpoint ((S p, S N), h) = h1.choose := by
    rw [AnnulusGraph.endpoint]
    exact dite_eq_left h1
  have h3 := expEndpoint_map S.symm h1.choose_spec
  rw [S.symm_apply_apply, S.symm_apply_apply, H] at h3
  rw [h2, h3, S.apply_symm_apply]

theorem circle_mirror (ω φ : Circ) : (((AddCircle.homeomorphCircle' (ω - φ) : Circle) : ℂ)).re = Real.Angle.cos ω * ((AddCircle.homeomorphCircle' φ : Circle) : ℂ).re + Real.Angle.sin ω * ((AddCircle.homeomorphCircle' φ : Circle) : ℂ).im ∧
    (((AddCircle.homeomorphCircle' (ω - φ) : Circle) : ℂ)).im = Real.Angle.sin ω * ((AddCircle.homeomorphCircle' φ : Circle) : ℂ).re - Real.Angle.cos ω * ((AddCircle.homeomorphCircle' φ : Circle) : ℂ).im := by
  induction ω using QuotientAddGroup.induction_on with | H a => ?_
  induction φ using QuotientAddGroup.induction_on with | H b => ?_
  have e (x : ℝ) : ((AddCircle.homeomorphCircle' (x : Circ) : Circle) : ℂ).re = Real.cos x ∧ ((AddCircle.homeomorphCircle' (x : Circ) : Circle) : ℂ).im = Real.sin x := by
    rw [AddCircle.homeomorphCircle'_apply_mk]
    simp [Circle.coe_exp, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  have s : ((a : ℝ) : Circ) - ((b : ℝ) : Circ) = ((a - b : ℝ) : Circ) := (AddCircle.coe_sub _ _ _).symm
  have ca : Real.Angle.cos ((a : ℝ) : Real.Angle) = Real.cos a := Real.Angle.cos_coe a
  have sa : Real.Angle.sin ((a : ℝ) : Real.Angle) = Real.sin a := Real.Angle.sin_coe a
  constructor
  · refine ((congrArg (fun z : Circ => ((AddCircle.homeomorphCircle' z : Circle) : ℂ).re) s).trans (e _).1).trans ?_
    rw [Real.cos_sub]
    exact (congrArg₂ (· + ·) (congrArg₂ (· * ·) ca (e b).1) (congrArg₂ (· * ·) sa (e b).2)).symm
  · refine ((congrArg (fun z : Circ => ((AddCircle.homeomorphCircle' z : Circle) : ℂ).im) s).trans (e _).2).trans ?_
    rw [Real.sin_sub]
    exact (congrArg₂ (· - ·) (congrArg₂ (· * ·) sa (e b).1) (congrArg₂ (· * ·) ca (e b).2)).symm

/-- The reflection of the annulus. -/
def cylinderMirror {T : ℝ} (ω : Circ) (q : HalfCylinder T) : HalfCylinder T := (q.1, ω - q.2)

theorem position_mirror (c : ℝ) (ω : Circ) (q : HalfCylinder (Real.artanh c)) : annulusCylinderPosition c (cylinderMirror ω q) = planeMirror ω (annulusCylinderPosition c q) := by
  obtain ⟨h1, h2⟩ := circle_mirror ω q.2
  rw [planeMirror_apply]
  ext i
  fin_cases i
  · refine (congrArg (annulusRadius c q.1 * ·) h1).trans ?_
    simp [annulusCylinderPosition]; ring
  · refine (congrArg (annulusRadius c q.1 * ·) h2).trans ?_
    simp [annulusCylinderPosition]; ring
  · rfl

theorem normal_mirror (c : ℝ) (ω : Circ) (q : HalfCylinder (Real.artanh c)) : articleAnnulusCylinderNormal c (cylinderMirror ω q) = planeMirror ω (articleAnnulusCylinderNormal c q) := by
  obtain ⟨h1, h2⟩ := circle_mirror ω q.2
  rw [planeMirror_apply]
  ext i
  fin_cases i
  · refine (congrArg (-(Real.cosh (q.1 : ℝ))⁻¹ * ·) h1).trans ?_
    simp [articleAnnulusCylinderNormal]; ring
  · refine (congrArg (-(Real.cosh (q.1 : ℝ))⁻¹ * ·) h2).trans ?_
    simp [articleAnnulusCylinderNormal]; ring
  · rfl

/-- The point of the sheet of height `v` at `q` is the end of one auxiliary geodesic only. -/
def SheetUnique (c : ℝ) (v : HalfCylinder (Real.artanh c) → ℝ) (q : HalfCylinder (Real.artanh c)) : Prop :=
  ∀ y, AnnulusGraph.ExpEndpoint (annulusCylinderPosition c q) (articleAnnulusCylinderNormal c q) (v q) y ↔ outerSheet c v q = y

/-- **The mirror image of a sheet** is the sheet with the reflected height. -/
theorem planeMirror_outerSheet {c : ℝ} (ω : Circ) {v : HalfCylinder (Real.artanh c) → ℝ} {q : HalfCylinder (Real.artanh c)} (hv : v (cylinderMirror ω q) = v q) (hu : SheetUnique c v q) :
    outerSheet c v (cylinderMirror ω q) = planeMirror ω (outerSheet c v q) := by
  have e (q : HalfCylinder (Real.artanh c)) : outerSheet c v q = AnnulusGraph.endpoint ((annulusCylinderPosition c q, articleAnnulusCylinderNormal c q), v q) := rfl
  rw [e, hv, position_mirror, normal_mirror, endpoint_map _ fun y => (hu y).trans (by rw [e]), ← e]

/-! ### The field of a symmetric doubling -/

theorem poleField_mirror (c : ℝ) {ω θ θ' : Circ} (h : θ' = ω - θ) (q : HalfCylinder (Real.artanh c)) :
    boundaryCylinderPoleFieldExtension c θ' (cylinderMirror ω q) = boundaryCylinderPoleFieldExtension c θ q := by
  subst h
  have e : cylinderMirror ω q = boundaryCylinderPoint c (ω - θ) ↔ q = boundaryCylinderPoint c θ := by
    constructor
    · intro k
      have k1 := congrArg Prod.fst k
      have k2 := congrArg Prod.snd k
      exact Prod.ext k1 (sub_right_injective k2)
    · rintro rfl; rfl
  unfold boundaryCylinderPoleFieldExtension
  by_cases k : q = boundaryCylinderPoint c θ
  · rw [dite_eq_left k, dite_eq_left (e.mpr k)]
  · rw [dite_eq_right k, dite_eq_right fun k' => k (e.mp k')]
    unfold boundaryCylinderPoleField
    refine congrArg₂ (· - ·) rfl (tsum_congr fun n => congrArg₂ (· * ·) rfl ?_)
    have s : ((n + 1) • (((cylinderMirror ω q).2 : Real.Angle) - (ω - θ : Circ)) : Real.Angle) = -((n + 1) • ((q.2 : Real.Angle) - θ)) := by
      rw [← smul_neg]
      congr 1
      change (ω - q.2 : Circ) - (ω - θ) = -(q.2 - θ)
      abel
    exact (congrArg Real.Angle.cos s).trans (Real.Angle.cos_neg _)

/-- **A mirror symmetry of a doubling without full centres**: `θ ↦ ω - θ` permutes the half centres and preserves the weights. -/
structure DoublingMirror {c : ℝ} {U W : Type} (A : FiniteDoublingData c U W) (ω : Circ) (ς : Equiv.Perm W) : Prop where
  no_full : IsEmpty U
  angle : ∀ j, A.boundaryAngle (ς j) = ω - A.boundaryAngle j
  weight : ∀ j, A.boundaryWeight (ς j) = A.boundaryWeight j

theorem DoublingMirror.field {c : ℝ} {U W : Type} [Fintype U] [Fintype W] {A : FiniteDoublingData c U W} {ω : Circ} {ς : Equiv.Perm W} (h : DoublingMirror A ω ς) (d : ℝ) (q : HalfCylinder (Real.artanh c)) :
    normalizedFiniteDoublingField d A (cylinderMirror ω q) = normalizedFiniteDoublingField d A q := by
  have := h.no_full
  unfold normalizedFiniteDoublingField
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) (by rw [Finset.univ_eq_empty (α := U), Finset.sum_empty, Finset.sum_empty])
  rw [← Equiv.sum_comp ς]
  exact Finset.sum_congr rfl fun j _ => by rw [h.weight, poleField_mirror c (h.angle j)]

theorem DoublingMirror.sheets {c : ℝ} {U W : Type} [Fintype U] [Fintype W] {A : FiniteDoublingData c U W} {ω : Circ} {ς : Equiv.Perm W} (h : DoublingMirror A ω ς) (τ d : ℝ) (i : Fin 2) (q : HalfCylinder (Real.artanh c)) :
    doublingSheets τ d A i (cylinderMirror ω q) = doublingSheets τ d A i q := by
  simp only [doublingSheets, finiteDoublingField, h.field]

theorem cylinderPoint_mirror (T c : ℝ) (p : ℝ × ℝ) : StackOuter.cylinderPoint T (sheetReflect c p) = cylinderMirror (c : Circ) (StackOuter.cylinderPoint T p) := Prod.ext rfl (AddCircle.coe_sub _ _ _)

/-- **The sheets of a symmetric doubling are invariant under the mirror.** -/
theorem doublingOuter_mirror {U W : Type} [Fintype U] [Fintype W] {d : ℝ} {A : FiniteDoublingData (realizationCriticalParameter d) U W} {c : ℝ} {ς : Equiv.Perm W} (h : DoublingMirror A (c : Circ) ς) (τ : ℝ) (i : Fin 2) {p : ℝ × ℝ}
    (hu : SheetUnique (realizationCriticalParameter d) (doublingSheets τ d A i) (StackOuter.cylinderPoint (Real.artanh (realizationCriticalParameter d)) p)) :
    doublingOuter d τ A i (sheetReflect c p) = planeMirror (c : Circ) (doublingOuter d τ A i p) := by
  unfold doublingOuter
  rw [cylinderPoint_mirror]
  exact planeMirror_outerSheet _ (h.sheets τ d i _) hu


end Steklov.Realization.Nonlinear
