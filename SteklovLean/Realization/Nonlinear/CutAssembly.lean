module

public import SteklovLean.Realization.Nonlinear.ChartChange
public import SteklovLean.Realization.Nonlinear.ChartEstimate
public import SteklovLean.Realization.Nonlinear.CutJumps
public import SteklovLean.Realization.Nonlinear.CutSides

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **thm:actualinverse, second assertion, at the interior points of a half cut of a glued surface.** `GlobalSourceAt` says that near the cut the sources of the neck and of the sheet are one continuous function in the normals of the two pieces. If the
value jump and the derivative jump vanish, the glued height is `C²` across the cut. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Interface Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_204a7d96_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

/-- **The charts of a surface at an interior point `(0, φ)` of a half cut.** `N` is the neck, `X` the sheet, `Zc` the chart of the cut, `g` the coordinate change to the neck, `m` the one to the sheet. -/
structure RegularCut (N X Zc : Pl → ExteriorAmbient) (g m : Pl → Pl) (s S φ : ℝ) (D : Set Pl) : Prop where
  coord : CutCoordinates g s S (0, φ)
  neck : ∀ᶠ x in 𝓝 ((0, φ) : Pl), N (g x) = Zc x
  neckSmooth : ContDiffAt ℝ 3 N (s * S, φ)
  neckInj : Function.Injective (fderiv ℝ N (s * S, φ))
  sheet : ∀ᶠ x in 𝓝 ((0, φ) : Pl), X (m x) = Zc x
  sheetSmooth : ∀ᶠ x in 𝓝 ((0, φ) : Pl), ContDiffAt ℝ 3 X (m x)
  exterior : ∀ᶠ x in 𝓝 ((0, φ) : Pl), 1 ≤ ‖Zc x‖
  inside : ∀ᶠ x in 𝓝 ((0, φ) : Pl), 0 < x.1 → m x ∈ D

/-- A chart is an immersion if it is one after a coordinate change. -/
theorem immersion_of_comp {X Zc : Pl → ExteriorAmbient} {m : Pl → Pl} {z : Pl} (e : ∀ᶠ y in 𝓝 z, X (m y) = Zc y) (hX : DifferentiableAt ℝ X (m z)) (hm : DifferentiableAt ℝ m z) (h : crossOf (fderiv ℝ Zc z) ≠ 0) :
    Function.Injective (fderiv ℝ X (m z)) := by
  refine injective_of_cross fun z' => h ?_
  have e' : fderiv ℝ Zc z = fderiv ℝ (fun y => X (m y)) z := (Filter.EventuallyEq.fderiv_eq e).symm
  rw [e', crossOf_comp hX hm, z']
  exact smul_zero _

/-- The chart of the cut is an immersion. -/
theorem RegularCut.immersion {N X Zc : Pl → ExteriorAmbient} {g m : Pl → Pl} {s S φ : ℝ} {D : Set Pl} (h : RegularCut N X Zc g m s S φ D) (hg : g (0, φ) = (s * S, φ)) :
    ∀ᶠ x in 𝓝 ((0, φ) : Pl), ContDiffAt ℝ 3 Zc x ∧ crossOf (fderiv ℝ Zc x) ≠ 0 := by
  have cg := h.coord.smooth.continuousAt
  have hN : ContDiffAt ℝ 3 N (g (0, φ)) := by rw [hg]; exact h.neckSmooth
  have c0 : crossOf (fderiv ℝ N (g (0, φ))) ≠ 0 := by rw [hg]; exact crossOf_ne_zero h.neckInj
  have cc : ContinuousAt (fun y => crossOf (fderiv ℝ N y)) (g (0, φ)) :=
    (crossOf_contDiff.continuous.continuousAt (x := fderiv ℝ N (g (0, φ)))).comp (hN.fderiv_right (m := 2) (by norm_num)).continuousAt
  filter_upwards [cg.eventually (cc.eventually_ne c0), cg.eventually (hN.eventually (by simp)), h.coord.smooth.eventually (by simp), h.coord.jacobian, eventually_eventually_nhds.mpr h.neck] with x h1 h2 h3 h4 h5
  refine ⟨(ContDiffAt.comp (g := N) x h2 h3).congr_of_eventuallyEq (h5.mono fun _ h => h.symm), ?_⟩
  have e : fderiv ℝ Zc x = fderiv ℝ (fun x => N (g x)) x := (Filter.EventuallyEq.fderiv_eq h5).symm
  rw [e, crossOf_comp (h2.differentiableAt (by norm_num)) (h3.differentiableAt (by norm_num))]
  exact smul_ne_zero h4 h1

variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ c0 : ℝ} {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ}
  {h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p}
  {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β}


omit [Fintype I] in
/-- The relations at the end of a neck, with the end written as `(s S, ψ)`. -/
theorem glued_cut_relations {D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯} {G : SurfaceCharts EF EH I T} {hα1 : (α : ℝ) ≤ 1} (hD : D.Reads hα1 G) {χ : ForceProfileCutoff} {x : BrokenHeights hF hH T hR α δ}
    {y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH} (h : D.IsGluedImage eF eH χ hα1 x y) (p : EH × Bool) (v0 : halfValueAt p y.2.2.1 = 0) (t0 : halfDerivativeAt p y.2.2.2 = 0) {ψ : ℝ} (hψ : |ψ| ≤ Real.pi / 2) {v : Pl → ℝ}
    (hv : v = chartHeight (filledDoublingC (T (eH p).1).d) R ((T (eH p).1).θH (eH p).2) ((SheetHeightData.mk (T (eH p).1) R hR α δ).toFun (x.2 (eH p).1))) {U : NeckC2HolderJet (neckDN_pos (hH p.1)).le α} (hU : U = (x.1.2.2.1 p.1).val)
    {Zc : Pl → ExteriorAmbient} (hZ : Zc = G.ZH (eH p).1 (eH p).2) :
    v (0, ψ) = endSign p.2 * heightJet (neckDN_pos (hH p.1)).le U 0 (endSign p.2 * SH p.1, ψ) ∧
      (|ψ| < Real.pi / 2 → ∀ P Q : ℝ, HasDerivWithinAt (fun ρ => v (ρ, ψ)) P (Ici 0) 0 → HasDerivWithinAt (fun θ => v (0, θ)) Q HalfAngle ψ →
        G.aH p.1 * Real.cosh (endSign p.2 * SH p.1) * (articleAuxiliaryRadialOmegaAmbient (0 + G.qH p.1 (bridgeCentre true)) / articleAuxiliaryRadialOmegaAmbient (0 + G.qH p.1 (G.YH p.1 (endSign p.2 * SH p.1, ψ))) *
          conormal (entries (jetOf (G.YH p.1)) (neckFactor 0 (G.qH p.1) (G.YH p.1)) (endSign p.2 * SH p.1, ψ)) fun m => heightJet (neckDN_pos (hH p.1)).le U m (endSign p.2 * SH p.1, ψ)) =
          R * (aux1 (chartEntries Zc (0, ψ)) * P + aux2 (chartEntries Zc (0, ψ)) * Q)) := by
  subst hv hU hZ
  have k := glued_half_cut hD h p v0 t0 ⟨ψ, abs_le.mp hψ⟩
  rw [cylinderEndpoint_val] at k
  exact k


end Steklov.Realization.Nonlinear
