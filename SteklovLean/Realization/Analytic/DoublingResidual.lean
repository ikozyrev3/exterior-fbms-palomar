module

public import SteklovLean.Realization.Analytic.BrokenIsomorphism
public import SteklovLean.Realization.Analytic.NeckCurvatureLimit
public import SteklovLean.Realization.Analytic.ResidualPoints
public import SteklovLean.Realization.Analytic.SheetCurvatureLimit

@[expose] public section

/-! **The residual of a moved solution on the doublings.** `γ, b ≥ 1`. Let `x₀` be a height on the surface of the force `0`, moved to the surfaces of all forces of the ball by the isomorphisms `eX F`, and let `y F = H_F(u_F) - Ψ z` be the reading of the projected equation at the moved height.
If the moved height solves the projected equation for `F₀`, then the values of `eY F (y F)` at all inner points of the necks and of the sheets tend to `0` for `F → F₀`. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Metric Function Jets Interface Collar Nonlinear
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeTail hiding jetOf
open SteklovLean.Realization.Finite.FreeBoundary
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_d7afe94d_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

namespace DoublingOperatorFamily
variable {γ b : ℕ} [NeZero γ] [NeZero b] {d : ℝ} {hd : 0 < d} {hd1 : d ≤ 1 / 2} {hc : 0 < realizationCriticalParameter d} {hc1 : realizationCriticalParameter d < 1} {χ : ForceProfileCutoff} {ψ : ℝ → ℝ} {α : ℝ≥0} {hα1 : (α : ℝ) ≤ 1}
  {δ C Λ0 K1 c0 : ℝ} {N0 : ℕ} {r₃ Kf Kh CZ CH : ℝ} {k : ℕ} (𝓕 : DoublingOperatorFamily γ b hd hd1 hc hc1 χ ψ α hα1 δ C Λ0 K1 c0 N0 r₃ Kf Kh CZ CH k)

/-- `eX F`, `eY F` are the changes of variables from the surface of the force `F` to that of the force `0`. -/
structure IsTransport (eX : ∀ F, 𝓕.Heights F ≃L[ℝ] 𝓕.Heights (zeroForce γ b d)) (eY : ∀ F, 𝓕.Data F ≃L[ℝ] 𝓕.Data (zeroForce γ b d)) : Prop where
  height : ∀ F, IsHeightTransport (B := doublingSheetBase γ b hd hd1 α δ) (m₀ := 𝓕.marks (zeroForce γ b d)) (m := 𝓕.marks F) (hF₀ := 𝓕.hF (zeroForce γ b d)) (hH₀ := 𝓕.hH (zeroForce γ b d)) (hF := 𝓕.hF F) (hH := 𝓕.hH F)
    (fun r => doublingMove γ b (𝓕.marks (zeroForce γ b d) r) F.1) (eX F)
  data : ∀ F, IsDataTransport (B := doublingSheetBase γ b hd hd1 α δ) (m₀ := 𝓕.marks (zeroForce γ b d)) (m := 𝓕.marks F) (𝔯₀ := 𝓕.𝔯 (zeroForce γ b d)) (𝔯 := 𝓕.𝔯 F) (h𝔯₀ := 𝓕.h𝔯 (zeroForce γ b d)) (h𝔯 := 𝓕.h𝔯 F)
    (fun r => doublingMove γ b (𝓕.marks (zeroForce γ b d) r) F.1) (eY F)

/-- The data of the force `0` tend to zero at all inner points of the necks and of the sheets. -/
structure PointsTendToZero {J : Type*} (l : Filter J) (y : J → 𝓕.Data (zeroForce γ b d)) : Prop where
  neckF : ∀ e (p : Icc (-neckLen γ b hd (zeroForce γ b d).1 (.inl e)) (neckLen γ b hd (zeroForce γ b d).1 (.inl e))), |p.1| < neckLen γ b hd (zeroForce γ b d).1 (.inl e) → ∀ φ : ℝ, Tendsto (fun j => values ((y j).1.1 e) (p, (φ : AddCircle (2 * Real.pi)))) l (𝓝 0)
  neckH : ∀ e (p : HalfAngularCylinder (neckLen γ b hd (zeroForce γ b d).1 (.inr e))), |p.1.1| < neckLen γ b hd (zeroForce γ b d).1 (.inr e) → |p.2.1| < Real.pi / 2 → Tendsto (fun j => values ((y j).1.2.2.1 e) p) l (𝓝 0)
  sheet : ∀ r p, filledDoublingA d < p.1 → (∀ j, sheetHole (doublingSheetBase γ b hd hd1 α δ).R (𝓕.marks (zeroForce γ b d) r).tF j < holeDist (sheetTau (𝓕.marks (zeroForce γ b d) r).tF j) (mixAngle (𝓕.marks (zeroForce γ b d) r).θF (𝓕.marks (zeroForce γ b d) r).θH j) p) →
    Tendsto (fun j => ((doublingSheetBase γ b hd hd1 α δ).source (𝓕.marks (zeroForce γ b d) r) c0 (𝓕.𝔯 (zeroForce γ b d) r) (𝓕.h𝔯 (zeroForce γ b d) r)).toFun ((y j).2.1 r) (sheetJetPoint (filledDoublingA d) p)) l (𝓝 0)

/-- The moved height `(eX F)⁻¹ x₀` satisfies the conditions at the force `F₀`: it solves the projected equation, its graph has the exact free boundary, and its values are smaller than the radius `η` of the flow. -/
structure SolvesAt (flow : Phase × ℝ → Phase) (η : ℝ) (eX : ∀ F, 𝓕.Heights F ≃L[ℝ] 𝓕.Heights (zeroForce γ b d)) (x₀ : 𝓕.Heights (zeroForce γ b d)) (F₀ : ForceBall γ b d) : Prop where
  projected : ((𝓕.W F₀).charts χ.χ ψ α δ).Projected flow (𝓕.hF F₀) (𝓕.hH F₀) (doublingSheetBase γ b hd hd1 α δ).pos δ χ hα1 (𝓕.𝔯 F₀) ((eX F₀).symm x₀)
  free : ((𝓕.W F₀).charts χ.χ ψ α δ).HasFreeBoundary (𝓕.hF F₀) (𝓕.hH F₀) (doublingSheetBase γ b hd hd1 α δ).pos δ flow ((eX F₀).symm x₀)
  norm : ‖x₀‖ < η
  sheet : ∀ r, ∀ p ∈ ((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks (zeroForce γ b d) r)).closed, |((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks (zeroForce γ b d) r)).toFun (x₀.2 r) p| < η

/-- The limits of the curvature on all necks and sheets, for one height moved to the surfaces of all forces. -/
structure HasCurvatureLimits (flow : Phase × ℝ → Phase) (η : ℝ) (F₀ : ForceBall γ b d) : Prop where
  neckF : ∀ e, NeckLimit flow η (neckLen γ b hd (zeroForce γ b d).1 (.inl e)) (fun F => neckLen γ b hd F.1 (.inl e)) (fun F => ((𝓕.W F).charts χ.χ ψ α δ).aF e) (fun F => ((𝓕.W F).charts χ.χ ψ α δ).placedF e) {φ | |φ| ≤ 6} univ F₀
  neckH : ∀ e, NeckLimit flow η (neckLen γ b hd (zeroForce γ b d).1 (.inr e)) (fun F => neckLen γ b hd F.1 (.inr e)) (fun F => ((𝓕.W F).charts χ.χ ψ α δ).aH e) (fun F => ((𝓕.W F).charts χ.χ ψ α δ).placedH e) {φ | |φ| < Real.pi / 2} {φ | |φ| < Real.pi / 2} F₀
  sheet : ∀ r, SheetLimit flow η (fun F => ((𝓕.W F).charts χ.χ ψ α δ).X r) (fun F => doublingMove γ b (𝓕.marks (zeroForce γ b d) r) F.1) {p | filledDoublingA d < p.1 ∧ p ∈ ((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks (zeroForce γ b d) r)).closed} F₀

/-- The changes of variables of the family: the necks for the force `0` are longer than `4`, and all necks and sheets are linked with those of the force `0`. -/
structure HasLinks : Prop where
  longF : ∀ e, 2 < neckLen γ b hd (zeroForce γ b d).1 (.inl e)
  longH : ∀ e, 2 < neckLen γ b hd (zeroForce γ b d).1 (.inr e)
  neck : ∀ (F : ForceBall γ b d) e, ∃ k, NeckLink (neckLen γ b hd (zeroForce γ b d).1 e) (neckLen γ b hd F.1 e) (neckStretch (neckLen γ b hd (zeroForce γ b d).1 e) (neckLen γ b hd F.1 e)) k
  sheet : ∀ (F : ForceBall γ b d) r, ∃ C K, SheetLink (doublingSheetBase γ b hd hd1 α δ) C K (𝓕.marks (zeroForce γ b d) r) (𝓕.marks F r) (doublingMove γ b (𝓕.marks (zeroForce γ b d) r) F.1)

variable {𝓕}
/-- **The residual of the moved solution tends to zero at the inner points.** -/
theorem SolvesAt.residual_points {flow : Phase × ℝ → Phase} {η : ℝ} {eX : ∀ F, 𝓕.Heights F ≃L[ℝ] 𝓕.Heights (zeroForce γ b d)} {eY : ∀ F, 𝓕.Data F ≃L[ℝ] 𝓕.Data (zeroForce γ b d)} {F₀ : ForceBall γ b d} {x₀ : 𝓕.Heights (zeroForce γ b d)}
    (sol : 𝓕.SolvesAt flow η eX x₀ F₀) (tr : 𝓕.IsTransport eX eY) (lk : 𝓕.HasLinks) (lim : 𝓕.HasCurvatureLimits flow η F₀)
    (ext : ∀ F, ((𝓕.W F).charts χ.χ ψ α δ).IsExterior (fun e => neckLen γ b hd F.1 (.inl e)) (fun e => neckLen γ b hd F.1 (.inr e)) (doublingSheetBase γ b hd hd1 α δ).R) {y : ∀ F, 𝓕.Data F}
    (hy : ∀ F, ((𝓕.W F).charts χ.χ ψ α δ).ReadsEquation flow (𝓕.hF F) (𝓕.hH F) χ hα1 ((eX F).symm x₀) (y F)) : 𝓕.PointsTendToZero (𝓝 F₀) fun F => eY F (y F) := by
  have hx (F : ForceBall γ b d) : MovedHeight (B := doublingSheetBase γ b hd hd1 α δ) (m₀ := 𝓕.marks (zeroForce γ b d)) (m := 𝓕.marks F) (hF₀ := 𝓕.hF (zeroForce γ b d)) (hH₀ := 𝓕.hH (zeroForce γ b d)) (hF := 𝓕.hF F) (hH := 𝓕.hH F)
      (fun r => doublingMove γ b (𝓕.marks (zeroForce γ b d) r) F.1) x₀ ((eX F).symm x₀) := by
    have h := (tr.height F).moved ((eX F).symm x₀)
    rwa [(eX F).apply_symm_apply x₀] at h
  have hd' (F : ForceBall γ b d) := (tr.data F).moved (y F)
  choose kn Ln using lk.neck
  choose Cs Ks Ls using lk.sheet
  refine ⟨fun e p hp φ => ?_, fun e p hp hφ => ?_, fun r p h1 h2 => ?_⟩
  · exact residual_neckF (B := doublingSheetBase γ b hd hd1 α δ) hx hd' hy ext sol.projected sol.free sol.norm e (lk.longF e) (fun F => Ln F (.inl e)) (lim.neckF e) p hp φ
  · exact residual_neckH (B := doublingSheetBase γ b hd hd1 α δ) hx hd' hy ext sol.projected sol.free sol.norm e (lk.longH e) (fun F => Ln F (.inr e)) (lim.neckH e) p hp hφ
  · exact residual_sheet (B := doublingSheetBase γ b hd hd1 α δ) hx hd' hy ext sol.projected sol.free r (sol.sheet r) (fun F => Ls F r) (fun F p => 𝓕.moved F r p) (lim.sheet r) p h1 h2
end DoublingOperatorFamily


/-- **The limits of the curvature and the changes of variables for all doublings of the family**, for all small `d`. -/
theorem doubling_curvature_limits (γ b : ℕ) [NeZero γ] [NeZero b] (χ : ForceProfileCutoff) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (N0 k : ℕ) (C Λ0 K1 c0 Kf Kh r₃ : ℝ) {CZ : ℝ} (CH : ℝ) (hCZ : 0 < CZ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1) (𝓕 : DoublingOperatorFamily γ b hd hd1 hc hc1 χ ψ α hα1.le δ C Λ0 K1 c0 N0 r₃ Kf Kh CZ CH k),
      𝓕.HasLinks ∧ ∀ {η : ℝ} {U : Set Phase} {flow : Phase × ℝ → Phase}, auxiliaryFlow η U flow → ContDiffOn ℝ ∞ flow (U ×ˢ ball (0 : ℝ) η) → (∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ U) → ∀ F₀, 𝓕.HasCurvatureLimits flow η F₀ := by
  have hm : 0 < forceMass χ.χ := force_mass_pos χ.smooth.continuous χ.nonneg χ.tsupport_subset χ.nonzero
  obtain ⟨C₀, l, links⟩ := doubling_sheet_links γ b hα hα1.le hδ hδ1 k
  filter_upwards [links, doubling_neck_links γ b, doubling_lengths_eq γ b, doubling_stretch_bounds γ b, doubling_forceMoves γ b, matchedCharts_isDoublingNecks γ b χ.χ ψ α Kf Kh,
    doubling_neck_curvature_tendsto γ b χ.smooth χ.even χ.tsupport_subset χ.nonneg hm hψ h0 h1 hM hα hα1 Kf Kh, doubling_sheet_curvature_tendsto γ b hCZ (moveRadius_pos γ b) (moveRadius_le γ b)] with d links neckLinks lens str moves isNecks curvN curvS
  intro hd hd1 hc hc1 𝓕
  obtain ⟨_, _, links⟩ := links
  have nF (F : ForceBall γ b d) : ‖F.1‖ ≤ d ^ 2 := mem_closedBall_zero_iff.mp F.2
  have hz₀ : (𝓕.W (zeroForce γ b d)).z.val = input γ b (branchRadius γ b) d 0 := (𝓕.W (zeroForce γ b d)).hz
  have h0' : ‖(0 : IndependentDoublingForces γ b)‖ ≤ d ^ 2 := nF (zeroForce γ b d)
  refine ⟨⟨fun e => ((str.1 e).1).trans_eq ((lens hd 0 h0').1 e), fun e => ((str.2 e).1).trans_eq ((lens hd 0 h0').2 e), fun F e => neckLinks hd F.1 (nF F) e, fun F r => ⟨_, _, (links F.1 (nF F) (𝓕.W (zeroForce γ b d)).z (𝓕.W F).z hz₀ (𝓕.W F).hz ((𝓕.W (zeroForce γ b d)).κ r) ((𝓕.W F).κ r)
    ((𝓕.W (zeroForce γ b d)).G r) ((𝓕.W F).G r) ((𝓕.W (zeroForce γ b d)).radii r) ((𝓕.W F).radii r)).2.1⟩⟩, ?_⟩
  intro η U flow fl hβ hV F₀
  have necks (F : ForceBall γ b d) := isNecks hd hd1 hc hc1 F.1 (nF F) (𝓕.W F).z (𝓕.W F).hz (fun e => neckDN_pos (𝓕.hF F e)) (fun e => neckDN_pos (𝓕.hH F e)) (𝓕.W F).h (𝓕.W F).a (𝓕.W F).B (𝓕.W F).gap (𝓕.W F).P (𝓕.W F).v (𝓕.W F).dataF (𝓕.W F).dataH (𝓕.W F).ZF (𝓕.W F).ZH (𝓕.W F).κ (𝓕.W F).G
  obtain ⟨cF, cH⟩ := curvN fl hβ hV
  refine ⟨fun e => ?_, fun e => ?_, fun r => ?_⟩
  · intro q₀ hq hA ex u w hw hu hs inj
    exact cF e _ ((lens hd 0 h0').1 e).symm (fun F => neckLen γ b hd F.1 (.inl e)) (fun F => ((𝓕.W F).charts χ.χ ψ α δ).aF e) (fun F => ((lens hd F.1 (nF F)).1 e).symm) (fun F => (necks F).waistF e) (fun F => ((𝓕.W F).charts χ.χ ψ α δ).placedF e) (fun F => (necks F).chartF e)
      F₀ q₀ hq hA ex u w hw (fun F q hq => hu F q hq trivial) hs inj
  · intro q₀ hq hA ex u w hw hu hs inj
    exact cH e _ ((lens hd 0 h0').2 e).symm (fun F => neckLen γ b hd F.1 (.inr e)) (fun F => ((𝓕.W F).charts χ.χ ψ α δ).aH e) (fun F => ((lens hd F.1 (nF F)).2 e).symm) (fun F => (necks F).waistH e) (fun F => ((𝓕.W F).charts χ.χ ψ α δ).placedH e) (fun F => (necks F).chartH e)
      F₀ q₀ hq hA ex u w hw hu hs inj
  · obtain ⟨_, _, curvS⟩ := curvS
    rintro q₀ ⟨hq, cl⟩ ex u w hw hu hs inj
    exact curvS fl hβ hV (𝓕.W (zeroForce γ b d)).z hz₀ (moves _ hz₀) F₀ r q₀ hq cl (fun F => ((𝓕.W F).charts χ.χ ψ α δ).X r) (fun F => 𝓕.chart_eq r F ▸ 𝓕.glued r F.1 F.2) ex u w hw hu hs inj


end Steklov.Realization.Analytic
