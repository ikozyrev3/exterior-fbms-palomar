module

public import SteklovLean.Realization.Analytic.SurfaceDifferences
public import SteklovLean.Realization.Assembly.CutJets

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **The space `X_M` of global heights**, for any charts `G : SurfaceCharts` of a glued surface.

`globalHeights G` is the subspace of the broken heights `x = (u, z)` whose 2-jets match (`JetsMatch`) at all inner points of all cuts. `isClosed_globalHeights`: the subspace is closed. -/
noncomputable section
open scoped NNReal Topology
open Set Filter Function
namespace Steklov.Realization.Analytic
open Holder Neck Collar Jets Interface
open SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
local instance localInstance_491f70fd_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

section
variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {T : I → ReferenceSheet} {R : ℝ} {α : ℝ≥0}
  (G : SurfaceCharts EF EH I T) (hF : ∀ e, neckDNThreshold ≤ SF e) (hH : ∀ e, neckDNThreshold ≤ SH e) (hR : 0 < R) (δ : ℝ) (eF : EF × Bool ≃ Σ i, Fin (T i).γ) (eH : EH × Bool ≃ Σ i, Fin (T i).β)

/-- **Global heights**: at every inner point of every cut the jets of the neck and of the sheet are the same jet on the surface. The normals of the neck and of the sheet are opposite at the end `-S` of a neck, hence the sign `endSign`. -/
structure SurfaceCharts.IsGlobal (x : BrokenHeights hF hH T hR α δ) : Prop where
  full : ∀ (p : EF × Bool) (φ : ℝ), (SheetHeightData.mk (T (eF p).1) R hR α δ).CutJetMatch (.inl (eF p).2) (G.X (eF p).1) (endSign p.2) (fun q => G.pF p.1 + G.qF p.1 (G.YF p.1 q)) (endSign p.2 * SF p.1, φ) φ
    (fun m => heightJet (neckDN_pos (hF p.1)).le (x.1.1 p.1) m (endSign p.2 * SF p.1, φ)) (x.2 (eF p).1)
  half : ∀ (p : EH × Bool) (φ : ℝ), |φ| < Real.pi / 2 → (SheetHeightData.mk (T (eH p).1) R hR α δ).CutJetMatch (.inr (eH p).2) (G.X (eH p).1) (endSign p.2) (fun q => G.qH p.1 (G.YH p.1 q)) (endSign p.2 * SH p.1, φ) φ
    (fun m => heightJet (neckDN_pos (hH p.1)).le (x.1.2.2.1 p.1).val m (endSign p.2 * SH p.1, φ)) (x.2 (eH p).1)

omit [Fintype EF] [Fintype EH] [Fintype I] in
theorem heightJet_combination {S : ℝ} (hS : 0 ≤ S) (k : ℝ) (U V : NeckC2HolderJet hS α) (m : Fin 6) (q : Pl) : heightJet hS (k • U + V) m q = k * heightJet hS U m q + heightJet hS V m q := by
  rw [heightJet_add, heightJet_smul]

omit [Fintype EF] [Fintype EH] [Fintype I] in
theorem heightJet_zero {S : ℝ} (hS : 0 ≤ S) (m : Fin 6) (q : Pl) : heightJet hS (0 : NeckC2HolderJet hS α) m q = 0 := by
  have := congrFun (congrFun (heightJet_smul hS 0 (0 : NeckC2HolderJet hS α)) m) q
  rwa [zero_smul, zero_mul] at this


/-- **The space `X_M`** of def:broken: the global heights form a subspace of the broken heights. -/
def SurfaceCharts.globalHeights : Submodule ℝ (BrokenHeights hF hH T hR α δ) where
  carrier := {x | G.IsGlobal hF hH hR δ eF eH x}
  zero_mem' := ⟨fun p φ => Eq.mpr (congrArg (fun J => SheetHeightData.CutJetMatch _ _ _ _ _ _ _ J _) (funext fun m => heightJet_zero _ m _)) SheetHeightData.cutMatch_zero, fun p φ _ => Eq.mpr (congrArg (fun J => SheetHeightData.CutJetMatch _ _ _ _ _ _ _ J _) (funext fun m => heightJet_zero _ m _)) SheetHeightData.cutMatch_zero⟩
  add_mem' := by
    intro x y hx hy
    refine ⟨fun p φ => ?_, fun p φ hφ => ?_⟩
    · have := (hx.full p φ).combination (hy.full p φ) 1
      simp only [← heightJet_combination, one_smul] at this
      exact this
    · have := (hx.half p φ hφ).combination (hy.half p φ hφ) 1
      simp only [← heightJet_combination, one_smul] at this
      exact this
  smul_mem' := by
    intro k x hx
    refine ⟨fun p φ => ?_, fun p φ hφ => ?_⟩
    · have := (hx.full p φ).combination SheetHeightData.cutMatch_zero k
      simp only [add_zero, ← congrFun (congrFun (heightJet_smul _ _ _) _) _] at this
      exact this
    · have := (hx.half p φ hφ).combination SheetHeightData.cutMatch_zero k
      simp only [add_zero, ← congrFun (congrFun (heightJet_smul _ _ _) _) _] at this
      exact this

end


end Steklov.Realization.Analytic
