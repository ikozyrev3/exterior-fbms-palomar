module

public import SteklovLean.Realization.Flux.CapCharts

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# The force map of the stackings

`stacking_forces`: **lem:pairing for the stackings**, for every small global Neumann height: the force at each half centre is
`P z` with `|P + 1| ≤ C(τ|log τ| + μ/s)`, where `s` is the waist. The bridges are the ones of `stacking_surface_auxiliary`.
-/

noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary
  SteklovLean.Realization.Finite.AnnulusGraph
local notation "E3" => ExteriorAmbient

/-- A half bridge of a stacking is placed in the surface, with the scale of the surface. -/
theorem stack_half_placed {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle} {o p : (i : ℕ) → Fin (N i) → ℝ} {ell : ℕ} {ρ : ℝ}
    {u : ℕ → stackCylinder → ℝ} {D : (i : ℕ) → Fin (N i) → StackHalfBridge} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1/120)
    (sets : ∀ k ∈ Finset.Icc 1 ell, sheetSetting a o p ell ρ (1/4) u D k)
    (pd : Pairwise fun x y : Σ i : Finset.Ioo 0 ell, Fin (N i) =>
      Disjoint ((D x.1 x.2).patch ρ (a x.1 x.2) (o x.1 x.2) (p x.1 x.2)) ((D y.1 y.2).patch ρ (a y.1 y.2) (o y.1 y.2) (p y.1 y.2)))
    {i : ℕ} (hi : i ∈ Finset.Ioo 0 ell) (j : Fin (N i)) :
    halfPlaced (D i j) ρ (stackFrame (a i j) (o i j) (p i j)) (stackSurface a o p ell ρ u D) ∧
      ∀ {s R : E3 → ℝ}, (D i j).placedScale ρ (a i j) (o i j) (p i j) s →
        (∀ X ∈ (D i j).patch ρ (a i j) (o i j) (p i j), R X = s X) →
        halfScaled (D i j) ρ (stackFrame (a i j) (o i j) (p i j)) R := by
  let L := stackFrame (a i j) (o i j) (p i j)
  have back (Y : E3) : stackRadius (a i j) (o i j) (p i j) (L Y) = flatRadius (chartPlane Y) := by
    change flatRadius (chartPlane (L.symm (L Y))) = _
    rw [L.symm_apply_apply]
  refine ⟨⟨fun Z hZ => .inr (mem_iUnion.mpr ⟨⟨i,hi⟩,mem_iUnion.mpr ⟨j,hZ⟩⟩),fun Y hY hr =>
    stack_patch_nhds hρ hρ1 sets pd hi j (mem_image_of_mem _ hY) (by rw [back]; exact hr)⟩,
    fun {s R} hs eR => ⟨fun Y hY => ?_,fun x hx => ?_⟩⟩
  · have h := (hs.1 (L Y) (mem_image_of_mem _ hY)).2.2.1
    rw [back] at h
    change _ ≤ R (L Y)
    rwa [eR _ (mem_image_of_mem _ hY)]
  · obtain ⟨m,e⟩ := hs.2.2.1 x hx
    refine ⟨?_,(eR _ m).trans e⟩
    obtain ⟨Y,hY,eY⟩ := m
    have e : Y = coreChart (D i j) x := L.injective eY
    rw [← e]
    exact hY

theorem halfInnerData_mono {A A' r τ a c β : ℝ} {B : ℝ → ℝ → ℝ} {v : ℂ → ℝ}
    (h : halfInnerData A r τ a c β B v) (ht : 0 < τ) (AA : A ≤ A') : halfInnerData A' r τ a c β B v := by
  obtain ⟨⟨k,t,mg⟩,ha,h₁,h₂,h₃,h₄,h₅⟩ := h
  refine ⟨⟨k,t,fun e he he1 => ?_⟩,ha,h₁.trans (mul_le_mul_of_nonneg_right AA ha.le),h₂.trans (mul_le_mul_of_nonneg_right AA ht.le),
    h₃.trans (mul_le_mul_of_nonneg_right AA ha.le),halfGapEstimate_mono AA ha h₄,h₅⟩
  have h := mg e he he1
  have e : A*(τ*|Real.log τ|)^2 ≤ A'*(τ*|Real.log τ|)^2 := mul_le_mul_of_nonneg_right AA (sq_nonneg _)
  refine ⟨h.smooth,h.mem,h.norm.trans AA,h.value,h.slope,h.hessian,h.center.trans e,fun R h₀ h₁ x hx => ?_⟩
  have e' := mul_le_mul_of_nonneg_right e (sq_nonneg R)
  obtain ⟨u₁,u₂⟩ := h.defect R h₀ h₁ x hx
  exact ⟨u₁.trans e',fun y hy => (u₂ y hy).trans (mul_le_mul_of_nonneg_right e' (Real.rpow_nonneg (by positivity) _))⟩


end SteklovLean.Realization.Flux
