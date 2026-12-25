module

public import SteklovLean.Realization.Finite.BridgeScaledChart

@[expose] public section

/-!
# The half bridges of a stacking have bounded geometry

`stack_half_scaled`: at every point of a half bridge there is a chart of the stacking surface with a universal constant at
the scale of the bridge.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale BridgeCurvature InitialError AnnulusGraph ScaledHolder FreeBoundary StackHalfBridge
local notation "Plane" => ℝ × ℝ

/-- **Charts of bounded geometry on the half bridges of a stacking**, at the scale `s` of the bridge. -/
theorem stack_half_scaled : ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle}
    {o p : (i : ℕ) → Fin (N i) → ℝ} {ell : ℕ} {τ : ℝ} {u : ℕ → stackCylinder → ℝ}
    {D : (i : ℕ) → Fin (N i) → StackHalfBridge}, 0 < Real.sqrt τ → 21*Real.sqrt τ ≤ 1/8192 →
    (∀ k ∈ Finset.Icc 1 ell, sheetSetting a o p ell (Real.sqrt τ) (1/4) u D k) →
    (Pairwise fun x y : Σ i : Finset.Ioo 0 ell, Fin (N i) =>
      Disjoint ((D x.1 x.2).patch (Real.sqrt τ) (a x.1 x.2) (o x.1 x.2) (p x.1 x.2))
        ((D y.1 y.2).patch (Real.sqrt τ) (a y.1 y.2) (o y.1 y.2) (p y.1 y.2))) →
    (∀ i ∈ Finset.Ioo 0 ell, ∀ j, (D i j).valid (Real.sqrt τ)) →
    (∀ i ∈ Finset.Ioo 0 ell, ∀ j, ∃ g₁ g₂ : Plane → stackCylinder,
      stackSheetGraph (a i j) (o i j) (p i j) (Real.sqrt τ) (u i) (stackBase a ell (Real.sqrt τ) i) g₁ ((D i j).outer (-1)) ∧
      stackSheetGraph (a i j) (o i j) (p i j) (Real.sqrt τ) (u (i+1)) (stackBase a ell (Real.sqrt τ) (i+1)) g₂ ((D i j).outer 1)) →
    (∀ i ∈ Finset.Ioo 0 ell, ∀ j, heightsRegular (D i j) (Real.sqrt τ)) →
    (∀ k ∈ Finset.Icc 1 ell, ∀ x ∈ stackCut a o p ell (Real.sqrt τ) k (u k), ∃ Φ,
      sheetExt (u k) (cylinderLift x x) Φ ∧ Injective (fderiv ℝ Φ (cylinderLift x x))) →
    ∀ {α S ε E : ℝ}, 0 ≤ S → 0 < ε → ε ≤ 1/16 → ∀ {i : ℕ}, i ∈ Finset.Ioo 0 ell → ∀ j : Fin (N i),
    halfRings (D i j) τ α S ε E → ∀ {s : ExteriorAmbient → ℝ}, (D i j).placedScale (Real.sqrt τ) (a i j) (o i j) (p i j) s →
    ∀ {X : ExteriorAmbient}, X ∈ (D i j).patch (Real.sqrt τ) (a i j) (o i j) (p i j) →
    (D i j).a ≤ s X ∧ ∃ Φ T y, surfaceChart (stackSurface a o p ell (Real.sqrt τ) u D) Φ T y ∧ Φ y = X ∧
      chartScale Φ y (s X) C := by
  obtain ⟨C,hC,bridge⟩ := bridge_scaled_chart
  refine ⟨C,hC,?_⟩
  intro N a o p ell τ u D hρ hρ1 sets pd V G reg ext α S ε E hS hε hε1 i hi j rings s hs X hX
  obtain ⟨s₁,_,s₃,_⟩ := hs
  let L := stackFrame (a i j) (o i j) (p i j)
  have back (Y : ExteriorAmbient) : stackRadius (a i j) (o i j) (p i j) (L Y) = flatRadius (chartPlane Y) := by
    change flatRadius (chartPlane (L.symm (L Y))) = _
    rw [L.symm_apply_apply]
  obtain ⟨Y,hY,rfl⟩ := hX
  refine bridge rings hρ (by linarith) hS hε hε1 (reg i hi j) L
    (fun Z hZ => .inr (mem_iUnion.mpr ⟨⟨i,hi⟩,mem_iUnion.mpr ⟨j,hZ⟩⟩))
    (fun Y hY hr => stack_patch_nhds hρ (by linarith) sets pd hi j (mem_image_of_mem _ hY) (by rw [back]; exact hr))
    (fun e y hy h => stack_seam_chart hρ hρ1 sets pd V G reg ext hi j (by fin_cases e <;> simp [sheetSign]) hy h)
    (t := fun Y => s (L Y)) (fun Y hY => ?_) (fun x hx => (s₃ x hx).2) hY
  obtain ⟨_,h⟩ := s₁ (L Y) (mem_image_of_mem _ hY)
  rwa [back] at h

end SteklovLean.Realization.Finite.StackOuter
