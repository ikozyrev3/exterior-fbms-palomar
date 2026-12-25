module

public import SteklovLean.Realization.Finite.BridgeScaledChart

@[expose] public section

/-!
# The half bridges of a doubling have bounded geometry

At every point `X` of a half bridge, up to the unit sphere and including the core, the tails, the matching annuli and the
seams, there is a chart of the doubling with a universal constant at the scale `s X` of the bridge
(`half_scaled_chart`).
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale BridgeCurvature InitialError AnnulusGraph ScaledHolder FreeBoundary
variable {U V : Type} [Fintype U] [Fintype V]

/-- **Charts of bounded geometry on a half bridge**, at the scale `s` of the bridge. The scale is at least the radius of
the waist. -/
theorem half_scaled_chart : ∃ C : ℝ, 0 < C ∧ ∀ {c τ d r : ℝ} {A : FiniteDoublingData c U V}
    {P : U ⊕ V → Set ExteriorAmbient}, doublingSetting A τ d P → 0 < Real.sqrt τ → Real.sqrt τ ≤ 1/400 →
    ∀ {α S ε E : ℝ}, 0 ≤ S → 0 < ε → ε ≤ 1/16 → ∀ (a : collarAtlas A τ d r) (D : HalfInputs V) (j : V),
    P (.inr j) = range (D.patch a j) → halfRings (D.chartBridge a j) τ α S ε E →
    heightsRegular (D.chartBridge a j) (Real.sqrt τ) →
    (seamChartedBy A τ d P (.inr j) halfPlane fun i y => halfFrame c (A.boundaryAngle j)
      (collarGraph (D.chartBridge a j) (Real.sqrt τ) (sheetSign i) y)) →
    ∀ {s : ExteriorAmbient → ℝ}, halfBridgeScale D a j s → ∀ {X : ExteriorAmbient}, X ∈ P (.inr j) →
    D.a j ≤ s X ∧ ∃ Φ D y, surfaceChart (doublingSurface A τ d P) Φ D y ∧ Φ y = X ∧ chartScale Φ y (s X) C := by
  obtain ⟨C,hC,bridge⟩ := bridge_scaled_chart
  refine ⟨C,hC,?_⟩
  intro c τ d r A P set hρ hρ1 α S ε E hS hε hε1 a D j hP rings reg seam s hs X hX
  let L := halfFrame c (A.boundaryAngle j)
  have eP : P (.inr j) = L '' range ((D.chartBridge a j).rectangle (Real.sqrt τ)) := hP.trans (D.patch_range a j)
  have back (Y : ExteriorAmbient) : centreRadius A (.inr j) (L Y) = flatRadius (chartPlane Y) := by
    change flatRadius (chartPlane (L.symm (L Y))) = _
    rw [L.symm_apply_apply]
  have mem {Y : ExteriorAmbient} (hY : Y ∈ range ((D.chartBridge a j).rectangle (Real.sqrt τ))) : L Y ∈ P (.inr j) := by
    rw [eP]; exact mem_image_of_mem _ hY
  obtain ⟨⟨s₁,_⟩,s₃,_⟩ := hs
  have hX' := hX
  rw [eP] at hX'
  obtain ⟨Y,hY,rfl⟩ := hX'
  refine bridge rings hρ hρ1 hS hε hε1 reg L (by rw [← eP]; exact fun Z hZ => .inr (mem_iUnion.mpr ⟨_,hZ⟩))
    (fun Y hY hr => ?_) (fun i y hy h => ?_) (t := fun Y => s (L Y)) (fun Y hY => ?_) (fun x hx => (s₃ x hx).2) hY
  · rw [← eP]
    exact set.patch_nhds (mem hY) (by rw [back]; exact hr)
  · obtain ⟨_,_,_,seam⟩ := seam i
    exact seam y hy h
  · obtain ⟨_,h⟩ := s₁ (L Y) (hP ▸ mem hY)
    rwa [back] at h

end SteklovLean.Realization.Finite.StackOuter
