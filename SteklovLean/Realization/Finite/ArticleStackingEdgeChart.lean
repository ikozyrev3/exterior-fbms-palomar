module

public import SteklovLean.Realization.Finite.ArticleCollarQuotient
public import SteklovLean.Realization.Finite.ArticlePregluingPatchLocalization
public import SteklovLean.Realization.Finite.ArticleStackingEdgeContact

@[expose] public section

/-! Half-bridge edges in the chart of the actual cut frame. The inverse cut frame
places a chart point in the ambient space; its edge coordinate is the second
chart coordinate. Small chart sets on the free-boundary plane are local edge sets. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale

/-- The inverse of the cut frame, as a linear isometry. -/
def stackFrame (θ : Real.Angle) (b p : ℝ) : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient :=
  (articleHalfRecenteringQTransposeLinearIsometryEquiv b p).symm.trans
    ((articleHalfRecenteringQTransposeLinearIsometryEquiv
      (articleAnnulusBoundaryChartDisplacement (4/5)) 0).symm.trans
        (articleAnnulusAzimuthRotationLinearIsometryEquiv θ))

theorem stackCutFrame_frame (θ : Real.Angle) (b p : ℝ) (X : ExteriorAmbient) :
    stackCutFrame θ b p (stackFrame θ b p X) = X := by
  unfold stackCutFrame stackFrame articleAnnulusInverseFrameLinear
  rw [Real.Angle.coe_toReal]
  simp only [LinearIsometryEquiv.trans_apply,ContinuousLinearMap.comp_apply]
  change articleHalfRecenteringQTransposeLinearIsometryEquiv b p
    (articleHalfRecenteringQTransposeLinearIsometryEquiv _ 0
      ((articleAnnulusAzimuthRotationLinearIsometryEquiv θ).symm _)) = X
  simp

theorem stackEdgeCoord_frame (θ : Real.Angle) (b p : ℝ) {Y : ExteriorAmbient}
    (hY : 0 < sphereChartDenom Y) :
    stackEdgeCoord θ b p (stackFrame θ b p (sphereChart Y)) = Y.ofLp 1 := by
  unfold stackEdgeCoord
  rw [stackCutFrame_frame,sphereChartInverse_leftInverse_of_denom_pos Y hY]

/-- The mark is close to the chart axis of the moved frame. -/
theorem stackFrame_axis_centre :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {ρ b p : ℝ}, 0 < ρ → ρ ≤ 1 → |b| ≤ κ*ρ → |p| ≤ κ*ρ →
      ∀ θ : Real.Angle, ‖stackFrame θ b p sphereChartXAxis - boundaryCentre θ‖ ≤ ρ/64 := by
  obtain ⟨κ,hκ,shift⟩ := stack_frame_shift
  refine ⟨κ,hκ,fun {ρ b p} hr hr1 hb hp θ => ?_⟩
  have h0 := (boundary_frame_band (by norm_num : (0:ℝ)<4/5) (by norm_num) θ
    (boundaryCentre θ)).1
  have hz : articleAnnulusInverseFrameLinear (4/5) θ.toReal 0 (boundaryCentre θ) =
      sphereChartXAxis := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    rw [h0]
    exact norm_eq_zero.mpr (sub_self _)
  have hc : stackFrame θ b p (stackCutFrame θ b p (boundaryCentre θ)) = boundaryCentre θ := by
    have inj : Function.Injective (stackCutFrame θ b p) := by
      intro X Y h
      obtain ⟨X',rfl⟩ := (stackFrame θ b p).surjective X
      obtain ⟨Y',rfl⟩ := (stackFrame θ b p).surjective Y
      rw [stackCutFrame_frame,stackCutFrame_frame] at h
      rw [h]
    exact inj (stackCutFrame_frame θ b p _)
  rw [← hc,← map_sub,LinearIsometryEquiv.norm_map,norm_sub_rev]
  have h1 : ‖sphereChartXAxis‖ ≤ 2 := by simp [sphereChartXAxis]
  have h2 := shift hr hr1 hb hp sphereChartXAxis h1
  unfold stackCutFrame
  rw [hz]
  exact h2

/-- Small chart sets on one side of the mark are local edge sets. -/
theorem localEdgeSet_of_chart :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {ρ b p : ℝ}, 0 < ρ → ρ ≤ 1/40 → |b| ≤ κ*ρ → |p| ≤ κ*ρ →
      ∀ (θ : Real.Angle) (side : Bool) (S : Set ExteriorAmbient),
      (∀ X ∈ S, ∃ Y : ExteriorAmbient, X = stackFrame θ b p (sphereChart Y) ∧
        ‖Y‖ ≤ 37/5*ρ ∧ |Y.ofLp 1| ≤ 4*ρ ∧ 0 < sideSign side * Y.ofLp 1) →
      localEdgeSet θ b p ρ side S := by
  obtain ⟨κ,hκ,axis⟩ := stackFrame_axis_centre
  refine ⟨κ,hκ,fun {ρ b p} hr hr1 hb hp θ side S hS X hX => ?_⟩
  obtain ⟨Y,rfl,hn,h1,hs⟩ := hS X hX
  have hd := sphereChartDenom_pos_of_norm_lt_one Y (by linarith)
  rw [stackEdgeCoord_frame θ b p hd]
  refine ⟨?_,h1,hs⟩
  have h2 := sphereChart_distance_xAxis_le_two_norm (Y := Y) (by linarith)
  have h3 : ‖stackFrame θ b p (sphereChart Y) - stackFrame θ b p sphereChartXAxis‖ ≤ 74/5*ρ := by
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    linarith
  linarith [norm_sub_le_norm_sub_add_norm_sub (stackFrame θ b p (sphereChart Y))
    (stackFrame θ b p sphereChartXAxis) (boundaryCentre θ),axis hr (by linarith) hb hp θ]


theorem forcedHalf_polar (χ : ℝ → ℝ) (a k c s φ : ℝ) (B : ℝ → ℝ → ℝ) :
    forcedHalf χ a k c B s φ = articlePregluingVerticalGraphPoint
      (fun _ => (forcedHalf χ a k c B s φ).ofLp 2) (ray φ (forcedFactor χ a k c s φ)) := by
  have hy : forcedHalf χ a k c B s φ 1 = forcedFactor χ a k c s φ * Real.sin φ :=
    (forced_horizontal true χ a k 0 c B s φ).2
  ext i
  fin_cases i
  · simp [ray,forced_first,mul_comm]
  · simp [ray,hy]
  · symm
    refine (articlePregluingVerticalGraphPoint_coord2 _ _).trans ?_
    rfl

/-- Polar form of a rectangle map in the chart: radius in `(0,4ρ]` and height
at most `6ρ`. -/
def polarRectangle (ρ : ℝ) (F : RectMap) : Prop :=
  ∀ p, ∃ r h : ℝ, 0 < r ∧ r ≤ 4*ρ ∧ |h| ≤ 6*ρ ∧
    F p = sphereChart (articlePregluingVerticalGraphPoint (fun _ => h) (ray p.2 r))

theorem polarRectangle.append {ρ : ℝ} {F G : RectMap} (f : polarRectangle ρ F)
    (g : polarRectangle ρ G) : polarRectangle ρ (appendRect F G) := by
  intro p
  unfold appendRect
  split
  · exact f _
  · exact g _

theorem collarRectangle_polar {ρ : ℝ} (hp : 0 < ρ) (rev : Bool) (f : ℝ × ℝ → ℝ)
    (hf : ∀ x ∈ halfCollar ρ, |f x| ≤ 6*ρ) : polarRectangle ρ (collarRectangle ρ rev f) := by
  intro p
  obtain ⟨hl,hu⟩ := radial_window hp rev p
  exact ⟨_,f (radialPoint ρ rev p),hp.trans_le hl,hu,hf _ (radial_mem hp rev p),rfl⟩

theorem extendedRectangle_polar {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ)
    (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1)
    (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {a k c ρ : ℝ} (ha : 0 < a) (hk : a*(14+3*|k|/4) ≤ 1/4)
    (hb : |c| ≤ 1/24) (hr : a*(Real.cosh 1 + 1) ≤ ρ)
    (B : ℝ → ℝ → ℝ) (gap : ℝ × ℝ → ℝ) (outer : ℝ → ℝ × ℝ → ℝ)
    (hh : bridgeHeightBounds χ a k c ρ B gap outer) :
    polarRectangle ρ (extendedRectangle χ a k c ρ B gap outer) := by
  have hp : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  refine ((collarRectangle_polar hp true _ (hh.2 (-1) (by norm_num))).append ?_).append
    (collarRectangle_polar hp false _ (hh.2 1 abs_one))
  intro p
  have hφ := abs_le.mpr p.2.property
  have hl := (forced_factor_bounds hc he hs hn hm ha (σ := longitudinal χ a k c ρ p)
    (k := k) (c := c) (by nlinarith [abs_nonneg k]) (by linarith) hφ).1
  have hu : forcedFactor χ a k c (longitudinal χ a k c ρ p) p.2 ≤ ρ :=
    (straighten hc he hs hn hm ha hk hb hr p).property.2
  exact ⟨_,_,lt_of_lt_of_le (by positivity) hl,by linarith,hh.1 _ p.2 hφ hu,
    congrArg sphereChart (forcedHalf_polar χ a k c _ p.2 B)⟩

/-- Each side of the actual pregluing rectangle, placed in the cut frame, is a
local edge set of its mark. -/
theorem rectangleSide_local :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {χ : ℝ → ℝ}, ContDiff ℝ ∞ χ → (∀ x, χ (-x) = χ x) →
      tsupport χ ⊆ Ioo (-1) 1 → (∀ x, 0 ≤ χ x) → 0 < forceMass χ →
      ∀ {a k c ρ b p : ℝ}, 0 < a → a*(14+3*|k|/4) ≤ 1/4 → |c| ≤ 1/24 →
      a*(Real.cosh 1 + 1) ≤ ρ → ρ ≤ 1/40 → |b| ≤ κ*ρ → |p| ≤ κ*ρ →
      ∀ (B : ℝ → ℝ → ℝ) (gap : ℝ × ℝ → ℝ) (outer : ℝ → ℝ × ℝ → ℝ),
      bridgeHeightBounds χ a k c ρ B gap outer → ∀ (θ : Real.Angle) (side : Bool),
      localEdgeSet θ b p ρ side (range (stackFrame θ b p ∘
        rectangleSide (extendedRectangle χ a k c ρ B gap outer) side)) := by
  obtain ⟨κ,hκ,H⟩ := localEdgeSet_of_chart
  refine ⟨κ,hκ,?_⟩
  intro χ hc he hs hn hm a k c ρ b p ha hk hb hr hr1 hbb hpp B gap outer hh θ side
  have hp : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  apply H hp hr1 hbb hpp θ side
  rintro _ ⟨t,rfl⟩
  obtain ⟨r,h,h0,h1,h2,e⟩ := extendedRectangle_polar hc he hs hn hm ha hk hb hr B gap outer hh
    (t,sideAngle side)
  have c0 : (ray (sideAngle side) r).1 = 0 := by
    cases side <;> simp [ray,sideAngle,edgeAngle,neg_div]
  have c1 : (ray (sideAngle side) r).2 = sideSign side * r := by
    cases side <;> simp [ray,sideAngle,edgeAngle,neg_div,sideSign]
  have c2 : sideSign side * sideSign side = 1 := by cases side <;> norm_num [sideSign]
  refine ⟨_,congrArg (stackFrame θ b p) e,?_,?_,?_⟩
  · apply le_of_sq_le_sq _ (by positivity)
    rw [sphereChart_norm_sq_coords]
    simp only [articlePregluingVerticalGraphPoint_coord0,articlePregluingVerticalGraphPoint_coord1,
      articlePregluingVerticalGraphPoint_coord2,c0,c1]
    have k1 : (sideSign side * r)^2 = r^2 := by rw [mul_pow,sq (sideSign side),c2,one_mul]
    rw [k1]
    have k2 : h^2 ≤ (6*ρ)^2 := sq_le_sq' (abs_le.mp h2).1 (abs_le.mp h2).2
    nlinarith
  · rw [articlePregluingVerticalGraphPoint_coord1,c1,abs_mul,abs_of_pos h0]
    have : |sideSign side| = 1 := by cases side <;> norm_num [sideSign]
    rw [this,one_mul]
    exact h1
  · rw [articlePregluingVerticalGraphPoint_coord1,c1,← mul_assoc,c2,one_mul]
    exact h0

end SteklovLean.Realization.Finite.BridgeScale
