module

public import SteklovLean.Realization.Analytic.DoublingNeckTransport
public import SteklovLean.Realization.Analytic.MatchedSheetConditions
public import SteklovLean.Realization.Analytic.SourceTransport

@[expose] public section

/-! **lem:continuity for the doubling with `γ, b ≥ 1`: the whole operator.** For one constructed surface for each force of the ball `|F| ≤ d²` the operators, transported to the broken spaces of the force `0`, are continuous in the
force in the operator norm. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Metric Function Jets Interface Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeTail hiding jetOf
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_64c740df_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- **The data of one constructed surface with the force `F`**, `γ, b ≥ 1`: the coordinates, the graphs, the bridges, the charts of the collars and the radii and matrices of the height norms. -/
structure GluedDoubling (γ b : ℕ) [NeZero γ] [NeZero b] {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1) (α r₃ Kf Kh CZ CH : ℝ) (k : ℕ)
    (F : IndependentDoublingForces γ b) where
  z : AdmissibleCriticalDoublingCoordinates γ b d
  hz : z.val = input γ b (branchRadius γ b) d F
  h : fullGraphs (referenceData γ b d z) (referenceWaist γ b d) d
  a : collarAtlas (referenceData γ b d z) (referenceWaist γ b d) d r₃
  B : ZMod γ → ℝ × ℝ → ℝ
  gap : ZMod γ → ℝ × ℝ → ℝ
  P : ZMod b → ℝ → ℝ → ℝ
  v : ZMod b → ℂ → ℝ
  dataF : ∀ i, fullMatchedData (referenceData γ b d z) (referenceWaist γ b d) d α Kf i (B i) (gap i)
  dataH : ∀ j, forcedHalfData (referenceData γ b d z) (referenceWaist γ b d) d α Kh j (P j) (v j)
  ZF : Bool → Fin γ → ℂ → ExteriorAmbient
  ZH : Bool → Fin b → ℂ → ExteriorAmbient
  graphF : ∀ r j, IsFullCollarGraph hc hc1 h (residue γ j) (B (residue γ j)) (gap (residue γ j)) (endSign r) CZ (ZF r j)
  graphH : ∀ r j, IsHalfCollarGraph a (residue b j) (P (residue b j)) (v (residue b j)) (endSign r) CZ (ZH r j)
  near : ∀ r j, HalfPiece (1 / 20) (CH * (Real.sqrt (referenceWaist γ b d) * |Real.log (referenceWaist γ b d)|)) (realizationCriticalParameter d)
    (Real.Angle.toReal ((referenceData γ b d z).boundaryAngle (residue b j))) (5 / 2 * Real.sqrt (referenceWaist γ b d)) (ZH r j)
  κ : Bool → Fin γ ⊕ Fin b → ℝ
  G : Bool → (Fin γ ⊕ Fin b → ℝ) ≃L[ℝ] (Fin γ ⊕ Fin b → ℝ)
  radii : ∀ r, SheetHeightRadii (sheetTau (β := b) (matchedHeights (referenceData γ b d z))) (mixAngle (matchedFullAngles (referenceData γ b d z)) (matchedHalfAngles (referenceData γ b d z)))
    (sheetHole (5 / 2 * Real.sqrt (referenceWaist γ b d)) (matchedHeights (referenceData γ b d z))) (κ r) (k * (1 + |Real.log (5 / 2 * Real.sqrt (referenceWaist γ b d))|) ^ k)

namespace GluedDoubling
variable {γ b : ℕ} [NeZero γ] [NeZero b] {d : ℝ} {hd : 0 < d} {hd1 : d ≤ 1 / 2} {hc : 0 < realizationCriticalParameter d} {hc1 : realizationCriticalParameter d < 1} {α r₃ Kf Kh CZ CH : ℝ} {k : ℕ}
  {F : IndependentDoublingForces γ b} (W : GluedDoubling γ b hd hd1 hc hc1 α r₃ Kf Kh CZ CH k F)

/-- The marks of the sheet `r`. -/
def marks (r : Bool) : SheetMarks γ b d := doublingSheetMarks W.z (W.κ r) (W.G r)

/-- The charts of the surface. -/
def charts (χ ψ : ℝ → ℝ) (α' : ℝ≥0) (δ : ℝ) : SurfaceCharts (Fin γ) (Fin b) Bool fun r => ((doublingSheetBase γ b hd hd1 α' δ).sheet (W.marks r)).T :=
  matchedCharts hd hd1 hc hc1 F W.z W.h W.a χ ψ W.B W.gap W.P W.v W.ZF W.ZH W.κ W.G
end GluedDoubling

/-- The map from the sheet `r` for the force `0` to that for the force `F`. -/
def doublingMove (γ b : ℕ) [NeZero γ] [NeZero b] {d : ℝ} (m₀ : SheetMarks γ b d) (F : IndependentDoublingForces γ b) : ℝ × ℝ → ℝ × ℝ :=
  moveMap (moveRadius γ b) (sheetTau m₀.tF) (mixAngle m₀.θF m₀.θH) (forceShift γ b d F) (heightDilation (sheetTau m₀.tF) (forceShift γ b d F))

/-- The force `0` as a point of the ball. -/
def zeroForce (γ b : ℕ) [NeZero γ] [NeZero b] (d : ℝ) : ForceBall γ b d := ⟨0, mem_closedBall_self (by positivity)⟩

/-- The lengths of the necks for the force `F`. -/
def neckLen (γ b : ℕ) [NeZero γ] [NeZero b] {d : ℝ} (hd : 0 < d) (F : IndependentDoublingForces γ b) : Fin γ ⊕ Fin b → ℝ := (normalizedData (branchRadius γ b) hd F (referenceWaist γ b d)).len

/-- **One constructed surface with its glued operator for each force of the ball**, `γ, b ≥ 1`. The scale functions `𝔯 F` are those of the force `0` composed with the maps of the sheets. No continuity in the force is assumed. -/
structure DoublingOperatorFamily (γ b : ℕ) [NeZero γ] [NeZero b] {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1) (χ : ForceProfileCutoff) (ψ : ℝ → ℝ) (α : ℝ≥0)
    (hα1 : (α : ℝ) ≤ 1) (δ C Λ0 K1 c0 : ℝ) (N0 : ℕ) (r₃ Kf Kh CZ CH : ℝ) (k : ℕ) where
  W : ∀ F : ForceBall γ b d, GluedDoubling γ b hd hd1 hc hc1 α r₃ Kf Kh CZ CH k F.1
  hF : ∀ (F : ForceBall γ b d) e, neckDNThreshold ≤ neckLen γ b hd F.1 (.inl e)
  hH : ∀ (F : ForceBall γ b d) e, neckDNThreshold ≤ neckLen γ b hd F.1 (.inr e)
  𝔯 : ForceBall γ b d → ∀ _ : Bool, FilledCylinder (filledDoublingA d) → ℝ
  h𝔯 : ∀ F r, ∀ p ∈ sheetClosedDomain (sheetTau ((W F).marks r).tF) (mixAngle ((W F).marks r).θF ((W F).marks r).θH) (sheetHole (doublingSheetBase γ b hd hd1 α δ).R ((W F).marks r).tF), 0 ≤ 𝔯 F r p
  moved : ∀ F r p, 𝔯 F r (cylinderMap (filledDoublingA d) (doublingMove γ b ((W (zeroForce γ b d)).marks r) F.1) p) = 𝔯 (zeroForce γ b d) r p
  scale : ∀ F, ∃ K r1, IsReferenceScaleFamily (fun r => ((doublingSheetBase γ b hd hd1 α δ).sheet ((W F).marks r)).T) (doublingSheetBase γ b hd hd1 α δ).R C Λ0 K1 d⁻¹ N0 K r1 (𝔯 F)
  D : ∀ F, PieceDifferences (hF F) (hH F) (fun r => ((doublingSheetBase γ b hd hd1 α δ).sheet ((W F).marks r)).T) (doublingSheetBase γ b hd hd1 α δ).pos α δ c0 (𝔯 F) (h𝔯 F)
  reads : ∀ F, (D F).Reads hα1 ((W F).charts χ.χ ψ α δ)

namespace DoublingOperatorFamily
variable {γ b : ℕ} [NeZero γ] [NeZero b] {d : ℝ} {hd : 0 < d} {hd1 : d ≤ 1 / 2} {hc : 0 < realizationCriticalParameter d} {hc1 : realizationCriticalParameter d < 1} {χ : ForceProfileCutoff} {ψ : ℝ → ℝ} {α : ℝ≥0} {hα1 : (α : ℝ) ≤ 1}
  {δ C Λ0 K1 c0 : ℝ} {N0 : ℕ} {r₃ Kf Kh CZ CH : ℝ} {k : ℕ} (𝓕 : DoublingOperatorFamily γ b hd hd1 hc hc1 χ ψ α hα1 δ C Λ0 K1 c0 N0 r₃ Kf Kh CZ CH k)

/-- The marks of the sheet `r` of the surface with the force `F`. -/
abbrev marks (F : ForceBall γ b d) (r : Bool) : SheetMarks γ b d := (𝓕.W F).marks r

theorem admissible (hα : 0 < (α : ℝ)) (hα1' : (α : ℝ) < 1) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hc0 : 0 < c0) (hC : 1 ≤ C) (hΛ0 : 0 ≤ Λ0) (F : ForceBall γ b d)
    (geo : (∀ j, filledDoublingA d + 1 ≤ (normalizedData (branchRadius γ b) hd F.1 (referenceWaist γ b d)).height j) ∧ (∀ j, (normalizedData (branchRadius γ b) hd F.1 (referenceWaist γ b d)).height j + 1 < filledDoublingT d + 12) ∧
      4 * (doublingSheetBase γ b hd hd1 α δ).R * (k * (1 + |Real.log (doublingSheetBase γ b hd hd1 α δ).R|) ^ k) ≤ 1)
    (cen : (normalizedData (branchRadius γ b) hd F.1 (referenceWaist γ b d)).Centres (matchedHeights (referenceData γ b d (𝓕.W F).z)) (matchedFullAngles (referenceData γ b d (𝓕.W F).z)) (matchedHalfAngles (referenceData γ b d (𝓕.W F).z))) (r : Bool) :
    ∃ K r1, SheetOperatorData.Admissible ⟨(doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks F r), c0, 𝓕.𝔯 F r, 𝓕.h𝔯 F r⟩ C Λ0 K r1 (k * (1 + |Real.log (doublingSheetBase γ b hd hd1 α δ).R|) ^ k) := by
  obtain ⟨g1, g2, g3⟩ := geo
  obtain ⟨K, r1, hs⟩ := 𝓕.scale F
  exact ⟨K r, r1 r, ⟨hα, hα1', hδ, hδ1, hc0, hC, hΛ0, hs.one_le_K r, hs.r1_pos r, hs.r1_le r, g3, fun j => (g1 j).trans_eq (cen.1 j).symm, fun j => (congrArg (· + 1) (cen.1 j)).trans_lt (g2 j), (𝓕.W F).radii r, hs.scale r⟩⟩

open Classical in
/-- The chart of the sheet `r` as a function of all forces, zero outside the ball. -/
def chart (r : Bool) (F : IndependentDoublingForces γ b) : ℝ × ℝ → ExteriorAmbient := if hF : F ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2) then ((𝓕.W ⟨F, hF⟩).charts χ.χ ψ α δ).X r else 0
open Classical in
/-- The collars of the sheet `r` as a function of all forces. -/
def collar (r : Bool) (F : IndependentDoublingForces γ b) : Fin γ ⊕ Fin b → ℂ → ExteriorAmbient := if hF : F ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2) then Sum.elim ((𝓕.W ⟨F, hF⟩).ZF r) ((𝓕.W ⟨F, hF⟩).ZH r) else 0

theorem chart_eq (r : Bool) (F : ForceBall γ b d) : 𝓕.chart r F.1 = ((𝓕.W F).charts χ.χ ψ α δ).X r := dite_eq_left F.2
theorem collar_eq (r : Bool) (F : ForceBall γ b d) : 𝓕.collar r F.1 = Sum.elim ((𝓕.W F).ZF r) ((𝓕.W F).ZH r) := dite_eq_left F.2

theorem glued (r : Bool) : ∀ F ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2), IsGluedSheet hc hc1 r CZ F (𝓕.chart r F) := fun F hF' =>
  (𝓕.chart_eq r ⟨F, hF'⟩).symm ▸ matchedCharts_isGluedSheet hd hd1 hc hc1 (𝓕.W ⟨F, hF'⟩).hz _ _ χ.χ ψ _ _ _ _ _ _ _ _ (𝓕.W ⟨F, hF'⟩).dataF (𝓕.W ⟨F, hF'⟩).dataH (𝓕.W ⟨F, hF'⟩).graphF (𝓕.W ⟨F, hF'⟩).graphH r

theorem collars (r : Bool) : ∀ F ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2), HasCollars d (sideSheet (endSign r)) F (𝓕.chart r F) (𝓕.collar r F) := fun F hF' => by
  rw [𝓕.chart_eq r ⟨F, hF'⟩, 𝓕.collar_eq r ⟨F, hF'⟩]
  exact matchedCharts_hasCollars hd hd1 hc hc1 (𝓕.W ⟨F, hF'⟩).hz _ _ χ.χ ψ _ _ _ _ _ _ _ _ r

/-- The heights on the pieces of the surface with the force `F`. -/
def Heights (F : ForceBall γ b d) : Type := BrokenHeights (𝓕.hF F) (𝓕.hH F) (fun r => ((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks F r)).T) (doublingSheetBase γ b hd hd1 α δ).pos α δ

/-- The data on the pieces of the surface with the force `F`. -/
def Data (F : ForceBall γ b d) : Type := BrokenData (fun r => ((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks F r)).T) (doublingSheetBase γ b hd hd1 α δ).pos α δ c0 (𝓕.𝔯 F) (𝓕.h𝔯 F) (fun e => neckLen γ b hd F.1 (.inl e)) (fun e => neckLen γ b hd F.1 (.inr e))

instance (F : ForceBall γ b d) : NormedAddCommGroup (𝓕.Heights F) := (inferInstance : NormedAddCommGroup (BrokenHeights (𝓕.hF F) (𝓕.hH F) (fun r => ((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks F r)).T) (doublingSheetBase γ b hd hd1 α δ).pos α δ))
instance (F : ForceBall γ b d) : NormedSpace ℝ (𝓕.Heights F) := (inferInstance : NormedSpace ℝ (BrokenHeights (𝓕.hF F) (𝓕.hH F) (fun r => ((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks F r)).T) (doublingSheetBase γ b hd hd1 α δ).pos α δ))
instance (F : ForceBall γ b d) : NormedAddCommGroup (𝓕.Data F) := (inferInstance : NormedAddCommGroup (BrokenData (fun r => ((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks F r)).T) (doublingSheetBase γ b hd hd1 α δ).pos α δ c0 (𝓕.𝔯 F) (𝓕.h𝔯 F) (fun e => neckLen γ b hd F.1 (.inl e)) (fun e => neckLen γ b hd F.1 (.inr e))))
instance (F : ForceBall γ b d) : NormedSpace ℝ (𝓕.Data F) := (inferInstance : NormedSpace ℝ (BrokenData (fun r => ((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks F r)).T) (doublingSheetBase γ b hd hd1 α δ).pos α δ c0 (𝓕.𝔯 F) (𝓕.h𝔯 F) (fun e => neckLen γ b hd F.1 (.inl e)) (fun e => neckLen γ b hd F.1 (.inr e))))

/-- The relation `𝒜 x = y` of the surface with the force `F`. -/
def IsImage (F : ForceBall γ b d) (x : 𝓕.Heights F) (y : 𝓕.Data F) : Prop := (𝓕.D F).IsGluedImage (doublingEquiv γ) (doublingEquiv b) χ hα1 x y

/-- The transported operator. -/
def conj (𝒜 : ∀ F, 𝓕.Heights F →L[ℝ] 𝓕.Data F) (eX : ∀ F, 𝓕.Heights F ≃L[ℝ] 𝓕.Heights (zeroForce γ b d)) (eY : ∀ F, 𝓕.Data F ≃L[ℝ] 𝓕.Data (zeroForce γ b d)) (F : ForceBall γ b d) :
    𝓕.Heights (zeroForce γ b d) →L[ℝ] 𝓕.Data (zeroForce γ b d) :=
  ((eY F).toContinuousLinearMap.comp (𝒜 F)).comp (eX F).symm.toContinuousLinearMap
end DoublingOperatorFamily

end Steklov.Realization.Analytic
