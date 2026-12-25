module

public import SteklovLean.Realization.Nonlinear.BrokenRemainder
public import SteklovLean.Realization.Nonlinear.SurfaceFreeBoundary

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **lem:nonlinear for the doublings**, both assertions for one constructed surface. `matched_freeBoundary`, `genusZero_freeBoundary`: for every surface with the data of the pregluing, all heights of def:broken with `‖u‖ ≤ ρ τ` have auxiliary graphs with the exact exterior free boundary.
`matched_nonlinear_lemma`, `genusZero_nonlinear_lemma`: the surfaces exist, and on the same ball the normalized curvature is `H(0) + 𝒜 u + R(u)` with `‖R(u) - R(u')‖ ≤ (D/τ) (‖u‖ + ‖u'‖) ‖u - u'‖`. The constants `ρ`, `D` do not depend on `d`, on the force and on the heights. -/
noncomputable section
open scoped NNReal Topology ContDiff
open Filter
namespace Steklov.Realization.Nonlinear
open Analytic
open Holder Neck Collar Jets Set Interface Function Metric
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.FreeBoundary
open SteklovLean.Realization.Finite.StackOuter hiding planeC
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
local instance localInstance_34b6131b_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem _root_.Steklov.Realization.Analytic.SurfaceCharts.HasRemainder.weaken {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
    {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ c0 : ℝ} {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ}
    {h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p} {G : SurfaceCharts EF EH I T} {flow : Phase × ℝ → Phase} {r r' K : ℝ}
    (h : G.HasRemainder (α := α) hF hH hR δ c0 𝔯 h𝔯 flow r K) (hr : r' ≤ r) : G.HasRemainder (α := α) hF hH hR δ c0 𝔯 h𝔯 flow r' K := by
  obtain ⟨f, f0, f1, f2⟩ := h
  exact ⟨f, f0, fun x hx => f1 x (hx.trans hr), f2.weaken hr le_rfl⟩

/-- **The first assertion of lem:nonlinear for `γ, b ≥ 1`**, for every surface with the data of the pregluing. -/
theorem matched_freeBoundary {η : ℝ} {V : Set Phase} {flow : Phase × ℝ → Phase} (fl : auxiliaryFlow η V flow) (hflow : ContDiffOn ℝ ∞ flow (V ×ˢ ball (0 : ℝ) η)) (hη : 0 < η)
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) (γ b : ℕ) [NeZero γ] [NeZero b] (χ : ForceProfileCutoff) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {Kf Kh r₃ CZ δs C₀ : ℝ} (hKf : 0 < Kf) (hKh : 0 < Kh) (hr : 0 < r₃) (hδs : 0 < δs) (hδs1 : 2 * δs ≤ 1 / 8192) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1),
      ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 → ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      let A := referenceData γ b d z
      let τ := referenceWaist γ b d
      let q := normalizedData (branchRadius γ b) hd F τ
      ∀ (hR : 0 < q.R) (hF : ∀ e, neckDNThreshold ≤ q.len (.inl e)) (hH : ∀ e, neckDNThreshold ≤ q.len (.inr e))
        (h : fullGraphs A τ d) (a : collarAtlas A τ d r₃) (B gap : ZMod γ → ℝ × ℝ → ℝ) (P : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ),
      h.ordered → (∀ i, fullMatchedData A τ d α Kf i (B i) (gap i)) → (∀ j, forcedHalfData A τ d α Kh j (P j) (v j)) →
        let G := fun i => h.cylinder hc hc1 i (B i) (gap i) χ.χ
        let D := forcedHalfInputs A τ d α P v χ.χ
        let Q := fun e => range (mixedBridge G (D.patch a) e)
        D.valid a Kh → (∀ i, h.attached hc hc1 i (G i)) → (∀ j, startEdge (D.patch a j) = a.arc 0 j ∧ endEdge (D.patch a j) = a.arc 1 j) → mixedAttachment A τ d G (D.patch a) →
        ∀ (s : ZMod γ ⊕ ZMod b → ExteriorAmbient → ℝ) (R : ExteriorAmbient → ℝ),
          (∀ i, fullBridgeScale h hc hc1 i (B i) (gap i) χ.χ (range (G i)) (s (.inl i))) → (∀ j, halfBridgeScale D a j (s (.inr j))) → doublingScale A τ d δs Q s R →
          doublingScaleEnds A τ δs C₀ R → centresApart A δs →
      ∀ (ZF : Bool → Fin γ → ℂ → ExteriorAmbient) (ZH : Bool → Fin b → ℂ → ExteriorAmbient),
        (∀ r j, IsFullCollarChart hc hc1 h (residue γ j) (B (residue γ j)) (gap (residue γ j)) (endSign r) CZ (ZF r j)) →
        (∀ r j, IsHalfCollarChart a (residue b j) (P (residue b j)) (v (residue b j)) (endSign r) CZ (ZH r j)) →
        (∀ r, CollarPieces (CZ * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10)) (realizationCriticalParameter d) (5 / 2 * Real.sqrt τ) (sheetTau (β := b) (matchedHeights A)) (mixAngle (matchedFullAngles A) (matchedHalfAngles A))
          (doublingOuter d τ A (sideSheet (endSign r))) (Sum.elim (ZF r) (ZH r))) →
        ∀ κ g, (∀ r j, κ r j ≤ 1) → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
        let T : Bool → ReferenceSheet := fun r => (matchedSheets hd hd1 F z r).toSheet (κ r) (g r)
        ∀ x : BrokenHeights hF hH T hR α δ, ‖x‖ ≤ ρ * τ → (matchedCharts hd hd1 hc hc1 F z h a χ.χ ψ B gap P v ZF ZH κ g).HasFreeBoundary hF hH hR δ flow x := by
  have hm : 0 < forceMass χ.χ := force_mass_pos χ.smooth.continuous χ.nonneg χ.tsupport_subset χ.nonzero
  have gp := half_pos (doublingSourceGamma_pos γ b)
  obtain ⟨m, hm0, edges⟩ := matched_edgeCharts γ b χ hψ h0 h1 hM (α := α) hα hα1 (CZ := CZ) hKf hKh hr
  obtain ⟨c, hc0, aux⟩ := matched_auxiliary γ b (C₀ := C₀) χ.smooth χ.even χ.tsupport_subset χ.nonneg hm hr hKf hKh hδs hδs1 hα hα1
  obtain ⟨_, _, slope⟩ := matched_slope γ b χ.smooth χ.even χ.tsupport_subset χ.nonneg hm hr hKf hKh hδs hδs1 hα hα1
  obtain ⟨_, _, win⟩ := matched_normal_window γ b one_pos one_pos
  refine ⟨edgeRadius c m (1 / 4), edgeRadius_pos hc0 hm0 (by norm_num), ?_⟩
  filter_upwards [edges, aux, slope, win, reference_weights γ b, waist_eventually_small gp one_pos, waist_eventually gp (Ioo_mem_nhdsGT (show 0 < η / c by positivity))]
    with d edges aux slope win wts sm1 sm2 hd hd1 hc hc1 F hF' z hz A τ q hR hF hH h a B gap P v ho dataF dataH G D Q hD hg hq hatt s R e1 e2 e3 e4 e5 ZF ZH yF yH pieces κ g hκ δ hδ hδ1 T x hx
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hv := (win F hF' z hz).1
  have sq := Real.mul_self_sqrt ht.le
  have s0 := Real.sqrt_nonneg τ
  have s1 : Real.sqrt τ ≤ 1 := sm1 _ hv
  have s2 : τ < η / c := (sm2 _ hv).2
  have t1 : τ ≤ Real.sqrt τ := by nlinarith
  obtain ⟨w1, w2⟩ := wts F hF' z hz
  obtain ⟨out, _⟩ := slope F hF' z hz h a B gap P v ho dataF dataH hc hc1 hD hg hq hatt e5 s R e3
  refine (edges hd hd1 hc hc1 F hF' z hz hF hH h a B gap P v ho dataF dataH hD hg hq hatt out ZF ZH yF yH pieces κ g).free_boundary hF hH hR δ hm0 (by norm_num) ht (t1.trans s1) ?_ (fun e => ?_) (fun e => ?_) hκ
    (fun _ => boundary_scale_half hd hd1) hδ hδ1 out hc0 (aux F hF' z hz h a B gap P v ho dataF dataH hc hc1 hD hg hq hatt s R e1 e2 e3 e4 e5) fl hflow hV (by rw [lt_div_iff₀ hc0] at s2; linarith) x hx
  · change τ ≤ 5 / 2 * Real.sqrt τ; linarith
  · change 1 / 4 * τ ≤ τ * A.fullWeight (residue γ e)
    have : 1 / 4 ≤ A.fullWeight (residue γ e) := by linarith [(w1 (residue γ e)).1]
    nlinarith
  · change 1 / 4 * τ ≤ τ * A.boundaryWeight (residue b e)
    have := (w2 (residue b e)).1
    nlinarith


end Steklov.Realization.Nonlinear
