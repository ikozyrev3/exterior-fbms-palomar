module

public import SteklovLean.Realization.Finite.DoublingSeamMap

@[expose] public section

/-!
# The seams of the half bridges of a doubling

The section of a sheet over the outer ring is `wideAtlas.source`, the inner part is the collar of the bridge.
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale StackHalfBridge
open FraserSargentProperEmbedding (HalfCylinder)
local notation "Plane" => ℝ × ℝ
variable {U V : Type} [Fintype U] [Fintype V]
variable {c τ d : ℝ} {A : FiniteDoublingData c U V} {P : U ⊕ V → Set ExteriorAmbient}

/-- The horizontal coordinate in the chart of the half bridge `j`. -/
def halfCoord (A : FiniteDoublingData c U V) (j : V) (X : ExteriorAmbient) : Plane :=
  chartPlane ((halfFrame c (A.boundaryAngle j)).symm X)

omit [Fintype U] [Fintype V] in
/-- The south pole of the chart is at distance two from the centre. -/
theorem half_chart_ne (hc : 0 < c) (hc1 : c < 1) (j : V) {X : ExteriorAmbient}
    (hX : ‖X-centrePoint A (.inr j)‖ ≤ 1) :
    (halfFrame c (A.boundaryAngle j)).symm X+sphereChartXAxis ≠ 0 := by
  let Y := (halfFrame c (A.boundaryAngle j)).symm X
  have near : ‖Y-sphereChartXAxis‖ ≤ 1 := by
    rw [(halfFrame_height hc hc1 (A.boundaryAngle j) X).2]
    exact hX
  intro e
  have h₁ : Y-sphereChartXAxis = (-2:ℝ) • sphereChartXAxis := by
    rw [show Y = _ from eq_neg_of_add_eq_zero_left e]
    module
  have h₂ : ‖sphereChartXAxis‖ = 1 := by simp [sphereChartXAxis]
  rw [h₁,norm_smul,h₂] at near
  norm_num at near

omit [Fintype U] [Fintype V] in
/-- A point which passes the cut test has horizontal radius at least `4ρ`. -/
theorem half_radius_of_cutTest (hc : 0 < c) (hc1 : c < 1) {ρ : ℝ} (j : V) {X : ExteriorAmbient}
    (hX : ‖X-centrePoint A (.inr j)‖ ≤ 1) (h : verticalCutTest A ρ (.inr j) X) :
    4*ρ ≤ centreRadius A (.inr j) X := by
  change halfCutTest ρ ((halfFrame c (A.boundaryAngle j)).symm X) at h
  exact Real.le_sqrt_of_sq_le ((halfCutTest_iff (half_chart_ne hc hc1 j hX)).mp h)

/-- **The seam data of a half bridge.** The hypothesis `loc` localizes the sheet near the centre, and `far` separates
the centres. -/
theorem half_seam {r s : ℝ} (hc : 0 < c) (hc1 : c < 1) (hT : Real.artanh c ≤ realizationCriticalHeight d)
    (ht : 0 < τ) (hρ1 : Real.sqrt τ ≤ 1/400) (H : doublingSetting A τ d P) (w : wideAtlas A τ d s)
    (a : collarAtlas A τ d r) (D : HalfInputs V) (i : Fin 2) (j : V)
    (hP : P (.inr j) = range (D.patch a j)) (hv : (D.chartBridge a j).valid (Real.sqrt τ))
    (hsep : separateShells A τ)
    (loc : ∀ q ∈ baseAway A (Real.sqrt τ),
      centreDistance (boundaryCylinderPoint c (A.boundaryAngle j)) q < 16*Real.sqrt τ →
      q ∈ collarPatch A τ s (A.boundaryAngle j) ∧
        0 ≤ (collarCoord c (A.boundaryAngle j) (outerSheet c (doublingSheets τ d A i) q)).1)
    (far : ∀ f, f ≠ .inr j → 40*Real.sqrt τ ≤ ‖centrePoint A (.inr j)-centrePoint A f‖) :
    seamChart A τ d P (.inr j) i halfPlane (halfCoord A j) (w.source i j)
      fun y => halfFrame c (A.boundaryAngle j) (collarGraph (D.chartBridge a j) (Real.sqrt τ) (sheetSign i) y) := by
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  let θ := A.boundaryAngle j
  let B := D.chartBridge a j
  let L := halfFrame c θ
  let E := outerSheet c (doublingSheets τ d A i)
  have hs := sheetSign_abs i
  have side : sheetSign i = 1 ∨ sheetSign i = -1 := by
    unfold sheetSign
    split
    · exact .inr rfl
    · exact .inl rfl
  have low {q : HalfCylinder (Real.artanh c)} (hq : q ∈ collarPatch A τ s θ) :
      (q.1 : ℝ) ≤ realizationCriticalHeight d+3 := by linarith [hq.1.2]
  have wide {y : Plane} (hy : y ∈ domRing halfPlane (4*Real.sqrt τ) (9/2*Real.sqrt τ)) :
      y ∈ wideHalfAnnulus (Real.sqrt τ) := seamRing_wide hρ hy
  have near {q : HalfCylinder (Real.artanh c)} (hq : q ∈ collarPatch A τ s θ) :
      ‖E q-centrePoint A (.inr j)‖ ≤ centreDistance (seamPole A (.inr j)) q+Real.sqrt τ/4 := by
    linarith [(abs_le.mp (H.distance i hq.1.1 (low hq) (.inr j))).2]
  have spec {y : Plane} (hy : y ∈ domRing halfPlane (4*Real.sqrt τ) (9/2*Real.sqrt τ)) :=
    w.source_spec i j (wide hy)
  obtain ⟨cont,mem,_,nh⟩ := collar_graph hv (by linarith) hs
  have a4 : B.a*(Real.cosh 1+1) ≤ Real.sqrt τ := hv.2.1.2.2.2
  have tail {y : Plane} (hy : y ∈ domRing halfPlane (3*Real.sqrt τ) (4*Real.sqrt τ)) :
      y ∈ tailPlane B.a (Real.sqrt τ) := ⟨hy.1,by linarith [hy.2.1],hy.2.2⟩
  have eP : P (.inr j) = L '' range (B.rectangle (Real.sqrt τ)) := hP.trans (D.patch_range a j)
  have f₁ (X) : flatRadius (halfCoord A j X) = centreRadius A (.inr j) X := rfl
  have f₂ (y : Plane) (hy : y ∈ domRing halfPlane (4*Real.sqrt τ) (9/2*Real.sqrt τ)) :
      w.source i j y ∈ verticalSheets A τ d i := (w.source_retained ht hsep i j (wide hy)).mpr hy.2.1
  have f₃ (y : Plane) (hy : y ∈ domRing halfPlane (4*Real.sqrt τ) (9/2*Real.sqrt τ)) :
      centreDistance (seamPole A (.inr j)) (w.source i j y) < 16*Real.sqrt τ := by
    have h : centreDistance (seamPole A (.inr j)) (w.source i j y) ≤ 15*Real.sqrt τ := (spec hy).2.2.1
    linarith
  have f₄ (y : Plane) (hy : y ∈ domRing halfPlane (4*Real.sqrt τ) (9/2*Real.sqrt τ)) :
      halfCoord A j (E (w.source i j y)) = y := (spec hy).2.2.2
  have f₅ : ContinuousOn (w.source i j) (domRing halfPlane (4*Real.sqrt τ) (9/2*Real.sqrt τ)) :=
    (w.source_lipschitz i j).continuousOn.mono fun y hy => wide hy
  have f₆ (y : Plane) (hy : y ∈ domRing halfPlane (4*Real.sqrt τ) (9/2*Real.sqrt τ)) :
      ContinuousAt (halfCoord A j) (E (w.source i j y)) := by
    have h := collarCoord_continuousAt (w.frame_ne i j ht (wide hy))
    exact h
  have f₇ : ContinuousOn (fun y => L (collarGraph B (Real.sqrt τ) (sheetSign i) y))
      (domRing halfPlane (3*Real.sqrt τ) (4*Real.sqrt τ)) :=
    L.continuous.comp_continuousOn (cont.mono fun y hy => tail hy)
  refine
    { closed := isClosed_le continuous_const continuous_fst
      radius := f₁
      mem := f₂
      close := f₃
      coord := f₄
      unique := ?_
      cont := f₅
      chart := f₆
      apart := ?_
      inner_mem := fun y hy => ?_
      inner_coord := fun y hy => ?_
      inner_cont := f₇
      inner_nhds := fun y hy => ?_
      rim := ?_ }
  · intro q hq hd y hy
    obtain ⟨h₁,h₂⟩ := loc q hq.1 hd
    change centreDistance (seamPole A (.inr j)) q < _ at hd
    have n := near h₁
    have test := (mem_iInter.mp hq.2 (.inr j)).resolve_left (not_le.mpr hd)
    have h₃ : 4*Real.sqrt τ ≤ flatRadius y := half_radius_of_cutTest hc hc1 j (by
      change ‖E q-_‖ ≤ 1
      linarith) test
    have m : y ∈ domRing halfPlane (4*Real.sqrt τ) (9/2*Real.sqrt τ) := ⟨h₂,h₃,hy⟩
    exact ⟨m,w.1.injOn i θ h₁ (spec m).1 (spec m).2.2.2.symm⟩
  · intro f hf y hy
    have h₁ := near (spec hy).1
    have h₂ : centreDistance (seamPole A (.inr j)) (w.source i j y) ≤ 15*Real.sqrt τ := (spec hy).2.2.1
    have h₃ := far f hf
    have h₄ := norm_sub_le_norm_sub_add_norm_sub (centrePoint A (.inr j)) (E (w.source i j y)) (centrePoint A f)
    rw [norm_sub_rev (centrePoint A (.inr j)) (E _)] at h₄
    change _ < ‖E (w.source i j y)-centrePoint A f‖
    linarith
  · rw [eP]
    exact mem_image_of_mem _ (mem y (tail hy))
  · change chartPlane (L.symm (L _)) = y
    rw [L.symm_apply_apply,(plane_collar (by linarith) hy.2.2).1]
  · rw [eP]
    have e₁ : 𝓝[L '' range (B.rectangle (Real.sqrt τ))] (L (collarGraph B (Real.sqrt τ) (sheetSign i) y)) =
        map (fun y => L (collarGraph B (Real.sqrt τ) (sheetSign i) y)) (𝓝[tailPlane B.a (Real.sqrt τ)] y) := by
      rw [show (fun y => L (collarGraph B (Real.sqrt τ) (sheetSign i) y)) =
        L ∘ collarGraph B (Real.sqrt τ) (sheetSign i) from rfl,← map_map,nh y (tail hy) (by linarith [hy.2.1])]
      exact (L.toHomeomorph.isEmbedding.map_nhdsWithin_eq _ _).symm
    exact e₁.le.trans (map_mono (nhdsWithin_mono _ fun z hz => ⟨hz.1,hz.2.2⟩))
  · intro y hy h
    have ha : y ∈ halfAnnulus (Real.sqrt τ) := by
      have e' : physicalRadiusFlatDisplacement y = flatRadius y := rfl
      exact ⟨hy,by rw [e']; linarith,by rw [e']; linarith⟩
    have ec : B.collar (Real.sqrt τ) (sheetSign i) y = a.height i j y := by
      have h0 : 0 ≤ articlePregluingRadiusSq y := by unfold articlePregluingRadiusSq; positivity
      have es : flatRadius y^2 = articlePregluingRadiusSq y := Real.sq_sqrt h0
      rw [← outerData_sign a j i]
      unfold StackHalfBridge.collar interpolant
      rw [articlePregluingThreeStageInterpolation_eq_outer hρ _ _ _ y (by
        rw [← es,h]; exact pow_le_pow_left₀ (by positivity) (by linarith) 2)]
      exact articlePregluingGraphBlend_eq_outer (by positivity) (by linarith) _ _ y (by rw [← es,h])
    have e₁ : collarGraph B (Real.sqrt τ) (sheetSign i) y = rimFrame c θ (a.sheet i j y) := by
      rw [← a.graph_eq i j ht ha]
      unfold collarGraph chartGraph articlePregluingVerticalGraphPoint
      rw [ec]
    change L (collarGraph B (Real.sqrt τ) (sheetSign i) y) = E (w.source i j y)
    rw [e₁]
    change L (L.symm (a.sheet i j y)) = _
    rw [L.apply_symm_apply]
    exact congrArg E (w.agree i j a ha).symm

end SteklovLean.Realization.Finite.StackOuter
