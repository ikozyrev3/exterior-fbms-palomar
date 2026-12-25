module

public import SteklovLean.Realization.Finite.ArticleStackingEdgeChart

@[expose] public section

/-! The three-sheet boundary count for the actual half-bridge rectangles. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
namespace SteklovLean.Realization.Finite.BridgeScale

/-- Data of one half bridge of the pregluing in its cut frame: force cutoff,
waist, trace-free coefficient, force, middle graph, half gap and the heights of
the lower (`-1`) and upper (`1`) outer sheet. -/
structure StackHalfBridge where
  χ : ℝ → ℝ
  a : ℝ
  k : ℝ
  c : ℝ
  B : ℝ → ℝ → ℝ
  gap : ℝ × ℝ → ℝ
  outer : ℝ → ℝ × ℝ → ℝ

namespace StackHalfBridge

def rectangle (D : StackHalfBridge) (ρ : ℝ) : RectMap :=
  extendedRectangle D.χ D.a D.k D.c ρ D.B D.gap D.outer

/-- Smallness, height bounds and embeddedness of the chart rectangle. -/
def valid (D : StackHalfBridge) (ρ : ℝ) : Prop :=
  (ContDiff ℝ ∞ D.χ ∧ (∀ x, D.χ (-x) = D.χ x) ∧ tsupport D.χ ⊆ Ioo (-1) 1 ∧
    (∀ x, 0 ≤ D.χ x) ∧ 0 < forceMass D.χ) ∧
  (0 < D.a ∧ D.a*(14+3*|D.k|/4) ≤ 1/4 ∧ |D.c| ≤ 1/24 ∧ D.a*(Real.cosh 1 + 1) ≤ ρ) ∧
  bridgeHeightBounds D.χ D.a D.k D.c ρ D.B D.gap D.outer ∧ IsClosedEmbedding (D.rectangle ρ)

/-- The edge arc of one side in the ambient space. -/
def edge (D : StackHalfBridge) (ρ : ℝ) (θ : Real.Angle) (b p : ℝ) (side : Bool)
    (t : Icc (0:ℝ) 1) : ExteriorAmbient :=
  stackFrame θ b p (rectangleSide (D.rectangle ρ) side t)

/-- The end of an edge on the lower (`-1`) or upper (`1`) outer graph. -/
def corner (D : StackHalfBridge) (ρ : ℝ) (θ : Real.Angle) (b p : ℝ) (side : Bool) (sign : ℝ) :
    ExteriorAmbient :=
  stackFrame θ b p (sphereChart (articlePregluingVerticalGraphPoint (D.outer sign)
    (0,sideSign side * (4*ρ))))

variable (D : StackHalfBridge) {ρ : ℝ} (θ : Real.Angle) (b p : ℝ) (side : Bool)

theorem edge_embedding (h : D.valid ρ) : IsClosedEmbedding (D.edge ρ θ b p side) := by
  have hi : IsClosedEmbedding (fun t : Icc (0:ℝ) 1 => (t,sideAngle side)) := by
    apply (show Continuous (fun t : Icc (0:ℝ) 1 => (t,sideAngle side)) by fun_prop).isClosedEmbedding
    intro s t e
    exact congrArg Prod.fst e
  exact (stackFrame θ b p).toHomeomorph.isClosedEmbedding.comp (h.2.2.2.comp hi)

theorem edge_ends (hρ : 0 < ρ) :
    D.edge ρ θ b p side ⟨0,by simp⟩ = D.corner ρ θ b p side (-1) ∧
      D.edge ρ θ b p side ⟨1,by simp⟩ = D.corner ρ θ b p side 1 := by
  obtain ⟨h0,h1⟩ := extendedRectangle_ends D.B D.gap D.outer D.χ D.a D.k D.c hρ
  have hr : ray (sideAngle side) (4*ρ) = (0,sideSign side * (4*ρ)) := by
    cases side <;> simp [ray,sideAngle,edgeAngle,neg_div,sideSign]
  constructor
  · have e := congrFun h0 (sideAngle side)
    unfold outerArc at e
    rw [hr] at e
    exact congrArg (stackFrame θ b p) e
  · have e := congrFun h1 (sideAngle side)
    unfold outerArc at e
    rw [hr] at e
    exact congrArg (stackFrame θ b p) e

end StackHalfBridge


end SteklovLean.Realization.Finite.BridgeScale
