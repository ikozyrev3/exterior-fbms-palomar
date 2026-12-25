module

public import SteklovLean.Realization.Finite.ArticleForcedFullCylinder
public import SteklovLean.Realization.Finite.ArticlePeriodPairing

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.FinitePunctureCompactness
end SteklovLean.FinitePunctureCompactness
namespace SteklovLean.FinitePunctureHausdorff
end SteklovLean.FinitePunctureHausdorff
namespace SteklovLean.FinitePunctureOpenCharts
end SteklovLean.FinitePunctureOpenCharts
namespace SteklovLean.FinitePunctureTopology
end SteklovLean.FinitePunctureTopology
namespace SteklovLean.FinitePunctureValueGluing
end SteklovLean.FinitePunctureValueGluing

@[expose] public section

/-! The increment of an angle along a path, computed by any real lift. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts

open scoped unitInterval

theorem angle_cover : IsCoveringMap ((↑) : ℝ → Real.Angle) :=
  AddCircle.isCoveringMap_coe (2 * Real.pi)

def angleStart (x : Real.Angle) : ((↑) : ℝ → Real.Angle) ⁻¹' {x} :=
  ⟨x.toReal,Real.Angle.coe_toReal x⟩

def angleIncrement {x y : Real.Angle} (p : Path x y) : ℝ :=
  (angle_cover.monodromy (.mk p) (angleStart x)).val - x.toReal

theorem angleIncrement_lift {x y : Real.Angle} (p : Path x y)
    (g : C(I,ℝ)) (hg : ∀ t, (g t : Real.Angle) = p t) :
    angleIncrement p = g 1 - g 0 := by
  let r : C(I,ℝ) := ⟨fun t => g t - g 0 + x.toReal,by fun_prop⟩
  have e : ((↑) : ℝ → Real.Angle) ∘ r = p := by
    funext t
    change ((g t - g 0 + x.toReal : ℝ) : Real.Angle) = p t
    rw [Real.Angle.coe_add,Real.Angle.coe_sub,hg,hg,p.source,Real.Angle.coe_toReal,sub_add_cancel]
  have e₀ : r 0 = (angleStart x).val := by simp [r,angleStart]
  unfold angleIncrement
  rw [angle_cover.monodromy_eq_apply_one (Γ := r) e e₀]
  simp [r]

theorem angleIncrement_add {x y z : Real.Angle} (p : Path x y) (q : Path y z) :
    angleIncrement (p.trans q) = angleIncrement p + angleIncrement q := by
  let a := angle_cover.monodromy (.mk p) (angleStart x)
  let r := angle_cover.liftPath q a.val (q.source.trans a.property.symm)
  have e : ((↑) : ℝ → Real.Angle) ∘ r = q := angle_cover.liftPath_lifts _ _ _
  have e₀ : r 0 = a.val := angle_cover.liftPath_zero _ _ _
  rw [angleIncrement_lift q r (congrFun e)]
  change (angle_cover.monodromy ((Path.Homotopic.Quotient.mk p).trans (.mk q))
    (angleStart x)).val - x.toReal = a.val - x.toReal + _
  rw [angle_cover.monodromy_trans_apply,angle_cover.monodromy_eq_apply_one (Γ := r) e e₀,e₀]
  abel

variable {X : Type} [TopologicalSpace X]
def angularPeriod (u : C(X,Real.Angle)) {x y : X} (p : Path x y) :=
  angleIncrement (p.map u.continuous)

theorem angularPeriod_real (u : C(X,Real.Angle)) :
    realPathPeriod (TopCat.of X) (fun p => angularPeriod u p) := by
  constructor
  · intro x y z p q
    dsimp only [angularPeriod]
    rw [Path.map_trans,angleIncrement_add]
  intro x y p q e
  have h : Path.Homotopic.Quotient.mk (p.map u.continuous) =
      .mk (q.map u.continuous) := Quotient.sound (e.map u)
  dsimp only [angularPeriod,angleIncrement]
  rw [h]

theorem angularPeriod_lift (u : C(X,Real.Angle)) {x y : X} (p : Path x y)
    (g : C(I,ℝ)) (hg : ∀ t, (g t : Real.Angle) = u (p t)) :
    angularPeriod u p = g 1 - g 0 := angleIncrement_lift _ g hg

theorem angularPeriod_constant (u : C(X,Real.Angle)) {x y : X} (p : Path x y)
    (a : Real.Angle) (h : ∀ t, u (p t) = a) : angularPeriod u p = 0 := by
  rw [angularPeriod_lift u p (.const _ a.toReal) (fun t =>
    (Real.Angle.coe_toReal _).trans (h t).symm)]
  exact sub_self _

def turnAngle (t : I) : Real.Angle := (2 * Real.pi * t.val : ℝ)

theorem turnAngle_continuous : Continuous turnAngle :=
  Real.Angle.continuous_coe.comp (continuous_const.mul continuous_subtype_val)

theorem cylinder_angle {C : fullCylinder → X} (h : IsClosedEmbedding C)
    {S : Set X} (cl : IsClosed S) (cov : S ∪ range C = univ)
    (hit : ∀ p, C p ∈ S → p.1 = 0 ∨ p.1 = 1) :
    ∃ u : C(X,Real.Angle), (∀ x ∈ S, u x = 0) ∧ ∀ p, u (C p) = turnAngle p.1 := by
  classical
  let e := h.isEmbedding.toHomeomorph
  let f (x : X) := if hx : x ∈ range C then turnAngle (e.symm ⟨x,hx⟩).1 else 0
  have onC (p) : f (C p) = turnAngle p.1 := by
    rw [show f (C p) = _ from dite_eq_left (mem_range_self (f := C) p)]
    change turnAngle (e.symm (e p)).1 = _
    rw [e.symm_apply_apply]
  have onS (x) (hx : x ∈ S) : f x = 0 := by
    by_cases m : x ∈ range C
    · obtain ⟨p,rfl⟩ := m
      rw [onC]
      rcases hit p hx with h|h <;> simp [turnAngle,h,Real.Angle.coe_two_pi]
    exact dite_eq_right m
  have a : ContinuousOn f S := continuousOn_const.congr onS
  have b : ContinuousOn f (range C) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (turnAngle_continuous.comp e.symm.continuous.fst).congr ?_
    rintro ⟨_,p,rfl⟩
    exact ((congrArg (fun z : fullCylinder => turnAngle z.1) (e.symm_apply_apply p)).trans
      (onC p).symm)
  have cont := a.union_of_isClosed b cl h.isClosed_range
  rw [cov,continuousOn_univ] at cont
  exact ⟨⟨f,cont⟩,onS,onC⟩

theorem angularPeriod_turn (u : C(X,Real.Angle)) {x y : X} (p : Path x y)
    (h : ∀ t, u (p t) = turnAngle t) : angularPeriod u p = 2 * Real.pi := by
  rw [angularPeriod_lift u p ⟨fun t => 2 * Real.pi * t.val,by fun_prop⟩ (fun t => (h t).symm)]
  simp

end SteklovLean.Realization.Finite.BridgeScale
