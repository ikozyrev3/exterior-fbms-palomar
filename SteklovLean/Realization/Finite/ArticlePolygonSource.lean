module

public import SteklovLean.Realization.Finite.ArticleSourceOpen

@[expose] public section

/-! A simultaneous realization of the polygon and its rim in the original parameters. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField CompactComplementEnds

abbrev bridgeTime := {t : Icc (0:ℝ) 1 // t.val ∈ Ioo (0:ℝ) 1}

def openBridgeCharts {V : Type} (F : V → RectMap) (M : Set ExteriorAmbient) :=
  ∀ j, ∃ g : bridgeTime × ↥coreAngles → ↥M, IsOpenEmbedding g ∧
    (∀ t a, (g (t,a)).val = F j (t.val,a)) ∧
    (∀ p, ‖(g p).val‖ = 1 ↔ |p.2.val| = Real.pi/2)

theorem sourceSeam.bridge_charts {D V : Type} [TopologicalSpace D]
    {l r : (Σ _ : V, ↥coreAngles) → D} {M : Set ExteriorAmbient}
    (e : Quot (sourceSeam l r) ≃ₜ ↥M) {F : V → RectMap}
    (er : ∀ p, (e (Quot.mk _ (.inr p))).val =
      bridgeFamilyMap (A := fun _ : V => ↥coreAngles) F p)
    (hx : ∀ j, rectangleExterior (F j)) : openBridgeCharts F M := by
  intro j
  let f : ↥coreAngles → (Σ _ : V, ↥coreAngles) := fun a => ⟨j,a⟩
  have hf : IsOpenEmbedding f := IsOpenEmbedding.sigmaMk (σ := fun _ : V => ↥coreAngles) (i := j)
  have H := e.isOpenEmbedding.comp ((sourceSeam.bridge_open l r).comp
    ((IsOpenEmbedding.id (X := bridgeTime)).prodMap hf))
  refine ⟨_,H,fun t a => er (t.val,⟨j,a⟩),?_⟩
  rintro ⟨t,a⟩
  change ‖(e (Quot.mk _ (.inr (t.val,⟨j,a⟩)))).val‖ = 1 ↔ |a.val| = Real.pi/2
  rw [er]
  exact (hx j (t.val,a)).2


end SteklovLean.Realization.Finite.BridgeScale
