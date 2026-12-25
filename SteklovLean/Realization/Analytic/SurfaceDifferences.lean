module

public import SteklovLean.Realization.Analytic.DoublingCuts
public import SteklovLean.Realization.Analytic.GluedOperator
public import SteklovLean.Realization.Analytic.NeckMaps
public import SteklovLean.Realization.Analytic.SheetPerturbationMap

@[expose] public section

/-! **The operator of a glued surface.** `SurfaceCharts` lists the charts of a surface made of necks and sheets: the necks, the sheets and the collars at the holes. `PieceDifferences.Reads` says
that the differences of the pieces are those of the surface: on each piece `𝒜₀` plus the difference is the normalized conjugated Jacobi operator of its chart, and at each cut the normalized
derivative along the auxiliary conormal. The estimates for the necks (`FullNeckMaps`, `HalfNeckMaps`), for the sheets (`IsPerturbation`) and for the cuts (`IsFullFlatDifference`,
`IsHalfFlatDifference`) give such differences. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set Interface Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeCurvature SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.BridgeScale
local instance localInstance_239f999a_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000

/-- An operator close to `J`, written as `J` plus its difference. -/
theorem exists_difference {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (J : X →L[ℝ] Y) {P : (X →L[ℝ] Y) → Prop} {ε : ℝ}
    (h : ∃ A : X →L[ℝ] Y, P A ∧ ‖A - J‖ ≤ ε) : ∃ N : X →L[ℝ] Y, P (J + N) ∧ ‖N‖ ≤ ε :=
  h.elim fun A hA => ⟨A - J, (add_sub_cancel J A).symm ▸ hA.1, hA.2⟩

/-- The negative of a small operator. -/
theorem exists_neg_operator {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {P : (X →L[ℝ] Y) → Prop} {ε : ℝ}
    (h : ∃ A : X →L[ℝ] Y, ‖A‖ ≤ ε ∧ P A) : ∃ N : X →L[ℝ] Y, P (-N) ∧ ‖N‖ ≤ ε :=
  h.elim fun A hA => ⟨-A, (neg_neg A).symm ▸ hA.2, (norm_neg A).trans_le hA.1⟩

/-- **The charts of a glued surface.** A full neck `e` is `pF e + qF e (YF e (σ, φ))` with the waist `aF e`, a half neck `qH e (YH e (σ, φ))` with the waist `aH e`; `X i` is the chart of the sheet
`i` in the coordinates `(t, θ)`; `ZF i j`, `ZH i j` are the charts of the collars in the coordinates `(ρ, φ)`, the cut is `ρ = 0`. -/
structure SurfaceCharts (EF EH I : Type) (T : I → ReferenceSheet) where
  aF : EF → ℝ
  YF : EF → ℝ × ℝ → ExteriorAmbient
  pF : EF → ExteriorAmbient
  qF : EF → ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient
  aH : EH → ℝ
  YH : EH → ℝ × ℝ → ExteriorAmbient
  qH : EH → ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient
  X : I → ℝ × ℝ → ExteriorAmbient
  ZF : ∀ i, Fin (T i).γ → ℝ × ℝ → ExteriorAmbient
  ZH : ∀ i, Fin (T i).β → ℝ × ℝ → ExteriorAmbient

section
variable {EF EH I : Type} {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ c0 : ℝ} {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ}
  {h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p}

/-- **The differences are those of the surface.** `IsPerturbation` is the reference operator minus the operator of the surface, hence the sign. -/
structure PieceDifferences.Reads (D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯) (hα1 : (α : ℝ) ≤ 1) (G : SurfaceCharts EF EH I T) : Prop where
  neckF : ∀ e U, ∀ p : Icc (-SF e) (SF e), |p.1| < SF e → ∀ φ : ℝ,
    values ((neckClosedC2JacobiCLM (neckDN_pos (hF e)).le hα1 + D.neckF e) U) (p, (φ : AddCircle (2 * Real.pi))) =
      (G.aF e * Real.cosh p.1) ^ 2 * conjJacobi (entries (jetOf (G.YF e)) (neckFactor (G.pF e) (G.qF e) (G.YF e)) (p.1, φ)) fun m => heightJet (neckDN_pos (hF e)).le U m (p.1, φ)
  neckH : ∀ e U, ∀ p : HalfAngularCylinder (SH e), |p.1.1| < SH e → |p.2.1| < Real.pi / 2 →
    values ((articleBrokenHalfNeckJacobiCLM (SH e) (neckDN_pos (hH e)) α hα1 + D.neckH e) U) p =
      (G.aH e * Real.cosh p.1.1) ^ 2 * conjJacobi (entries (jetOf (G.YH e)) (neckFactor 0 (G.qH e) (G.YH e)) (p.1.1, p.2.1)) fun m => heightJet (neckDN_pos (hH e)).le U.val m (p.1.1, p.2.1)
  endF : ∀ e r U, ∀ φ : ℝ, let t := cylinderEndpoint (neckDN_pos (hF e)) r
    let W := fun Y => articleAuxiliaryRadialOmegaAmbient (G.pF e + G.qF e Y)
    values ((neckC2RadialTraceCLM (neckDN_pos (hF e)).le α t + D.endF e r) U).val.1 (φ : AddCircle (2 * Real.pi)) =
      G.aF e * Real.cosh t.1 * (W (bridgeCentre false) / W (G.YF e (t.1, φ)) *
        conormal (entries (jetOf (G.YF e)) (neckFactor (G.pF e) (G.qF e) (G.YF e)) (t.1, φ)) fun m => heightJet (neckDN_pos (hF e)).le U m (t.1, φ))
  endH : ∀ e r U, ∀ x : NeckHalfAngle, |x.1| < Real.pi / 2 → let t := cylinderEndpoint (neckDN_pos (hH e)) r
    let W := fun Y => articleAuxiliaryRadialOmegaAmbient (0 + G.qH e Y)
    ((neckHalfC1RadialTraceCLM (neckDN_pos (hH e)).le α t + D.endH e r) U).val.val.1 x =
      G.aH e * Real.cosh t.1 * (W (bridgeCentre true) / W (G.YH e (t.1, x.1)) *
        conormal (entries (jetOf (G.YH e)) (neckFactor 0 (G.qH e) (G.YH e)) (t.1, x.1)) fun m => heightJet (neckDN_pos (hH e)).le U.val m (t.1, x.1))
  sheet : ∀ i, (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).IsPerturbation (G.X i) (-D.sheet i)
  holeF : ∀ i j, IsFullFlatDifference (SheetHeightData.mk (T i) R hR α δ) ((T i).tF j).val ((T i).θF j) (filledDoublingScale (T i).d ((T i).tF j).val) R (G.ZF i j) (D.holeF i j)
  holeH : ∀ i j, IsHalfFlatDifference (SheetHeightData.mk (T i) R hR α δ) (filledDoublingC (T i).d) R ((T i).θH j) (G.ZH i j) (D.holeH i j)

/-- **The estimates of the pieces give the differences of the surface.** -/
theorem SurfaceCharts.exists_differences (G : SurfaceCharts EF EH I T) (hα1 : (α : ℝ) ≤ 1) {ε : ℝ}
    (nF : ∀ e, FullNeckMaps (neckDN_pos (hF e)) α hα1 (G.aF e) (G.YF e) (G.pF e) (G.qF e) ε)
    (nH : ∀ e, HalfNeckMaps (neckDN_pos (hH e)) α hα1 (G.aH e) (G.YH e) (G.qH e) ε)
    (sh : ∀ i, ∃ L : (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).Space →L[ℝ] (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.Space,
      ‖L‖ ≤ ε ∧ (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).IsPerturbation (G.X i) L)
    (cF : ∀ i j, ∃ L : (SheetHeightData.mk (T i) R hR α δ).Space →L[ℝ] CircleC1Jet α,
      IsFullFlatDifference (SheetHeightData.mk (T i) R hR α δ) ((T i).tF j).val ((T i).θF j) (filledDoublingScale (T i).d ((T i).tF j).val) R (G.ZF i j) L ∧ ‖L‖ ≤ ε)
    (cH : ∀ i j, ∃ L : (SheetHeightData.mk (T i) R hR α δ).Space →L[ℝ] HalfNeumannC1Jet α,
      IsHalfFlatDifference (SheetHeightData.mk (T i) R hR α δ) (filledDoublingC (T i).d) R ((T i).θH j) (G.ZH i j) L ∧ ‖L‖ ≤ ε) :
    ∃ D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯, D.Small ε ∧ D.Reads hα1 G := by
  have hs (S : ℝ) (hS : 0 < S) (r : Bool) : |(cylinderEndpoint hS r).1| = S := by
    rw [cylinderEndpoint_val]
    cases r <;> simp [endSign, abs_of_pos hS]
  choose A a1 a2 using fun e => exists_difference (neckClosedC2JacobiCLM (neckDN_pos (hF e)).le hα1) (nF e).1
  choose A' a1' a2' using fun e r => exists_difference (neckC2RadialTraceCLM (neckDN_pos (hF e)).le α (cylinderEndpoint (neckDN_pos (hF e)) r)) ((nF e).2 (cylinderEndpoint (neckDN_pos (hF e)) r))
  choose B b1 b2 using fun e => exists_difference (articleBrokenHalfNeckJacobiCLM (SH e) (neckDN_pos (hH e)) α hα1) (nH e).1
  choose B' b1' b2' using fun e r => exists_difference (neckHalfC1RadialTraceCLM (neckDN_pos (hH e)).le α (cylinderEndpoint (neckDN_pos (hH e)) r))
    ((nH e).2 (cylinderEndpoint (neckDN_pos (hH e)) r) (hs _ _ r))
  choose L l1 l2 using fun i => exists_neg_operator (sh i)
  choose M m1 m2 using cF
  choose N n1 n2 using cH
  exact ⟨⟨A, B, A', B', L, M, N⟩, ⟨a2, b2, a2', b2', l2, m2, n2⟩, ⟨a1, b1, a1', b1', l1, m1, n1⟩⟩
end


end Steklov.Realization.Analytic
