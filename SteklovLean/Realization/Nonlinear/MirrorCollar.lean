module

public import SteklovLean.Realization.Flux.HalfBase
public import SteklovLean.Realization.Nonlinear.MirrorFrames

@[expose] public section

/-! **The outer heights at mirrored half centres.** In the frame of a half centre the sheets of a doubling are graphs over a half annulus (`collarAtlas`). A mirror of the doubling carries the graph at the half centre `j` to the graph at the
mirrored half centre, with `y ↦ -y` (`outerData_mirror`), wherever the points of the sheets are reached by one geodesic only. This holds if the heights are small (`sheetUnique_of_small`). -/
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
local notation "Circ" => AddCircle (2 * Real.pi)
local notation "Pl" => ℝ × ℝ
local notation "flp" => SteklovLean.Realization.Flux.flip

/-- **Small heights are reached by one geodesic only.** -/
theorem sheetUnique_of_small : ∃ ε : ℝ, 0 < ε ∧ ∀ {c : ℝ} (v : HalfCylinder (Real.artanh c) → ℝ) (q : HalfCylinder (Real.artanh c)), 1 ≤ ‖annulusCylinderPosition c q‖ → ‖articleAnnulusCylinderNormal c q‖ = 1 →
    |v q| ≤ ε * ‖annulusCylinderPosition c q‖ → SheetUnique c v q := by
  obtain ⟨ε, hε, h⟩ := endpoint_relative
  exact ⟨ε, hε, fun v q h1 h2 h3 y => (h _ _ _ h1 h2 h3).2.1 y⟩

section
variable {c τ d r : ℝ} {U W : Type} [Fintype U] [Fintype W] {A : FiniteDoublingData c U W} {ω : Circ} {ς : Equiv.Perm W}

theorem rimFrame_mirror (c : ℝ) {ω θ θ' : Real.Angle} (h : θ' = ω - θ) (Z : E3) : rimFrame c θ' (planeMirror ω Z) = mirrorIso (rimFrame c θ Z) := by
  rw [halfFrame_symm, halfFrame_symm, LinearIsometryEquiv.symm_apply_eq, planeMirror_halfFrame c h, LinearIsometryEquiv.apply_symm_apply]

theorem collarCoord_mirror (c : ℝ) {ω θ θ' : Real.Angle} (h : θ' = ω - θ) (Z : E3) : collarCoord c θ' (planeMirror ω Z) = flp (collarCoord c θ Z) ∧ rimHeight c θ' (planeMirror ω Z) = rimHeight c θ Z := by
  unfold collarCoord rimHeight
  rw [rimFrame_mirror c h, mirrorIso_apply, SteklovLean.Realization.Flux.mirror_inverse]
  exact ⟨rfl, rfl⟩

theorem centreDistance_mirror (ω : Circ) (p q : HalfCylinder (Real.artanh c)) : centreDistance (cylinderMirror ω p) (cylinderMirror ω q) = centreDistance p q := by
  unfold centreDistance
  rw [position_mirror, position_mirror, LinearIsometryEquiv.dist_map]

omit [Fintype U] in
theorem DoublingMirror.pole (h : DoublingMirror A ω ς) (j : W) : boundaryCylinderPoint c (A.boundaryAngle (ς j)) = cylinderMirror ω (boundaryCylinderPoint c (A.boundaryAngle j)) := Prod.ext rfl (h.angle j)

omit [Fintype U] in
theorem DoublingMirror.patch (h : DoublingMirror A ω ς) (j : W) {q : HalfCylinder (Real.artanh c)} (hq : q ∈ collarPatch A τ r (A.boundaryAngle j)) : cylinderMirror ω q ∈ collarPatch A τ r (A.boundaryAngle (ς j)) := by
  have := h.no_full
  refine ⟨⟨fun k => ?_, hq.1.2⟩, ?_⟩
  · match k with
    | .inl k => exact (IsEmpty.false k).elim
    | .inr k =>
      obtain ⟨k, rfl⟩ := ς.surjective k
      change _ ≤ centreDistance (boundaryCylinderPoint c (A.boundaryAngle (ς k))) _
      rw [h.pole, centreDistance_mirror]
      exact hq.1.1 (.inr k)
  · refine lt_of_eq_of_lt ?_ hq.2
    have e : ((cylinderMirror ω q).2 - A.boundaryAngle (ς j) : Circ) = -(q.2 - A.boundaryAngle j) := by
      rw [h.angle]
      change ω - q.2 - (ω - A.boundaryAngle j) = _
      abel
    change max |(q.1 : ℝ) - Real.artanh c| |Real.Angle.toReal ((cylinderMirror ω q).2 - A.boundaryAngle (ς j) : Circ)| = max |(q.1 : ℝ) - Real.artanh c| |Real.Angle.toReal (q.2 - A.boundaryAngle j : Circ)|
    rw [e]
    exact congrArg _ (Real.Angle.abs_toReal_neg _)

theorem flip_halfAnnulus {ρ : ℝ} {y : Pl} (hy : y ∈ BridgeScale.halfAnnulus ρ) : flp y ∈ BridgeScale.halfAnnulus ρ := by
  have e : physicalRadiusFlatDisplacement (flp y) = physicalRadiusFlatDisplacement y := by simp [physicalRadiusFlatDisplacement, SteklovLean.Realization.Flux.flip]
  exact ⟨hy.1, by rw [e]; exact hy.2⟩

/-- **The sheets over mirrored half centres.** -/
theorem DoublingMirror.height (h : DoublingMirror A ω ς) (a : collarAtlas A τ d r) (i : Fin 2) (j : W) {y : Pl} (hy : y ∈ BridgeScale.halfAnnulus (Real.sqrt τ))
    (hu : SheetUnique c (doublingSheets τ d A i) (a.source i j y)) :
    a.source i (ς j) (flp y) = cylinderMirror ω (a.source i j y) ∧ a.sheet i (ς j) (flp y) = planeMirror ω (a.sheet i j y) ∧ a.height i (ς j) (flp y) = a.height i j y := by
  obtain ⟨p1, -, p3⟩ := a.source_spec i j hy
  obtain ⟨q1, -, q3⟩ := a.source_spec i (ς j) (flip_halfAnnulus hy)
  have m : outerSheet c (doublingSheets τ d A i) (cylinderMirror ω (a.source i j y)) = planeMirror ω (outerSheet c (doublingSheets τ d A i) (a.source i j y)) := planeMirror_outerSheet ω (h.sheets τ d i _) hu
  have co := collarCoord_mirror c (ω := ω) (θ := A.boundaryAngle j) (θ' := A.boundaryAngle (ς j)) (h.angle j) (outerSheet c (doublingSheets τ d A i) (a.source i j y))
  have s : a.source i (ς j) (flp y) = cylinderMirror ω (a.source i j y) := by
    refine (a.unique i (ς j) (flip_halfAnnulus hy)).unique ⟨q1, q3⟩ ⟨h.patch j p1, ?_⟩
    rw [m]
    exact co.1.trans (congrArg _ p3)
  have t : a.sheet i (ς j) (flp y) = planeMirror ω (a.sheet i j y) := (congrArg (outerSheet c (doublingSheets τ d A i)) s).trans m
  refine ⟨s, t, ?_⟩
  change rimHeight c _ (a.sheet i (ς j) (flp y)) = _
  rw [t]
  exact co.2

/-- **The outer heights at mirrored half centres.** -/
theorem outerData_mirror (h : DoublingMirror A ω ς) (a : collarAtlas A τ d r) (hu : ∀ i j, ∀ y ∈ BridgeScale.halfAnnulus (Real.sqrt τ), SheetUnique c (doublingSheets τ d A i) (a.source i j y)) (j : W) (s : ℝ) {y : Pl}
    (hy : y ∈ BridgeScale.halfAnnulus (Real.sqrt τ)) : a.outerData (ς j) s (flp y) = a.outerData j s y :=
  (h.height a _ j hy (hu _ j y hy)).2.2
end


end Steklov.Realization.Nonlinear
