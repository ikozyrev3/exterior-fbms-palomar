module

public import SteklovLean.Realization.Nonlinear.GenusZeroEdgeCharts
public import SteklovLean.Realization.Nonlinear.SurfaceFreeBoundary

@[expose] public section

/-! **lem:nonlinear for the doublings of genus zero**, both assertions for one constructed surface; see `MatchedLemma`. -/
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
local instance localInstance_d9943291_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- **The first assertion of lem:nonlinear in genus zero**, for every surface with the data of the pregluing. -/
theorem genusZero_freeBoundary {b : ℕ} {η : ℝ} {V : Set Phase} {flow : Phase × ℝ → Phase} (fl : auxiliaryFlow η V flow) (hflow : ContDiffOn ℝ ∞ flow (V ×ˢ ball (0 : ℝ) η)) (hη : 0 < η)
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) (χ : ForceProfileCutoff) (hb : 1 ≤ b) [NeZero b] {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {K r₃ CZ δs C₀ : ℝ} (hK : 0 < K) (hr : 0 < r₃) (hδs : 0 < δs) (hδs1 : 2 * δs ≤ 1 / 8192) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hR : 0 < articleDoublingCutRadius (genusZeroOffsets hb) d)
      (hF : ∀ e, neckDNThreshold ≤ articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inl e))
      (hH : ∀ e, neckDNThreshold ≤ articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inr e)),
      let A := genusZeroNativeData b d
      let τ := genusZeroWaist b d
      ∀ (a : collarAtlas A τ d r₃) (B : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ), polygonFields d B v → polygonMarks d B →
        let D : HalfInputs (ZMod b) := ⟨χ.χ, fun _ => τ, fun _ => 0, α, B, v⟩
        let F := D.patch a
        let Q : Fin 0 ⊕ ZMod b → Set ExteriorAmbient := Sum.elim (fun k => Fin.elim0 k) fun j => range (F j)
        D.valid a K → Topology.IsClosedEmbedding (bridgeFamilyMap (A := fun _ : ZMod b => ↥coreAngles) F) →
        (∀ j, startEdge (F j) = a.arc 0 j ∧ endEdge (F j) = a.arc 1 j) →
        realizesAttachment (retainedSheets A τ d) (⋃ j, range (F j))
          (fun p : Σ _ : ZMod b, ↥coreAngles => startEdge (F p.1) p.2)
          (fun p : Σ _ : ZMod b, ↥coreAngles => endEdge (F p.1) p.2)
          (bridgeFamilyMap (A := fun _ : ZMod b => ↥coreAngles) F) →
        ∀ (s : Fin 0 ⊕ ZMod b → ExteriorAmbient → ℝ) (R : ExteriorAmbient → ℝ),
          (∀ j, halfBridgeScale D a j (s (.inr j))) → doublingScale A τ d δs Q s R → doublingScaleEnds A τ δs C₀ R → centresApart A δs →
      ∀ Z : Bool → Fin b → ℂ → ExteriorAmbient,
        (∀ r j, IsHalfCollarChart a (residue b j) (B (residue b j)) (v (residue b j)) (endSign r) CZ (Z r j)) →
        (∀ r, CollarPieces (CZ * (Real.sqrt τ * |Real.log τ|)) (realizationCriticalParameter d) (5 / 2 * Real.sqrt τ) (sheetTau (d := d) (β := b) fun j : Fin 0 => j.elim0) (mixAngle (fun j : Fin 0 => j.elim0) (polygonAngles b d))
          (doublingOuter d τ A (sideSheet (endSign r))) (Sum.elim (fun j : Fin 0 => j.elim0) (Z r))) →
        ∀ κ g, (∀ r j, κ r j ≤ 1) → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
        let T : Bool → ReferenceSheet := fun r => (genusZeroSheets hb hd hd1 r).toSheet (κ r) (g r)
        ∀ x : BrokenHeights hF hH T hR α δ, ‖x‖ ≤ ρ * τ → (genusZeroCharts hb hd hd1 a χ.χ ψ B v Z κ g).HasFreeBoundary hF hH hR δ flow x := by
  have hm : 0 < forceMass χ.χ := force_mass_pos χ.smooth.continuous χ.nonneg χ.tsupport_subset χ.nonzero
  have gp := genusZeroGamma_pos b
  obtain ⟨m, hm0, edges⟩ := genusZero_edgeCharts hb χ hψ h0 h1 hM (α := α) hα hα1 (CZ := CZ) hK hr
  obtain ⟨c, hc0, aux⟩ := genusZero_auxiliary b (C₀ := C₀) χ.smooth χ.even χ.tsupport_subset χ.nonneg hm hr hK hδs hδs1 hα hα1
  obtain ⟨_, _, slope⟩ := genusZero_slope b χ.smooth χ.even χ.tsupport_subset χ.nonneg hm hr hK hδs hδs1 hα hα1
  refine ⟨edgeRadius c m 1, edgeRadius_pos hc0 hm0 one_pos, ?_⟩
  filter_upwards [edges, aux, slope, waist_eventually_small gp one_pos, waist_eventually gp (Ioo_mem_nhdsGT (show 0 < η / c by positivity))]
    with d edges aux slope sm1 sm2 hd hd1 hR hF hH A τ a B v hf hk D F Q hD emb hq hatt s R e2 e3 e4 e5 Z yH pieces κ g hκ δ hδ hδ1 T x hx
  have ht : 0 < τ := genusZeroWaist_pos b d
  have sq := Real.mul_self_sqrt ht.le
  have s0 := Real.sqrt_nonneg τ
  have s1 : Real.sqrt τ ≤ 1 := sm1 _ le_rfl
  have s2 : τ < η / c := (sm2 _ le_rfl).2
  have t1 : τ ≤ Real.sqrt τ := by nlinarith
  obtain ⟨out, _⟩ := slope a B v hf hk hD emb hq hatt e5 s R e3
  refine (edges hd hd1 hH a B v hf hk hD emb hq hatt out Z yH pieces κ g).free_boundary hF hH hR δ hm0 one_pos ht (t1.trans s1) ?_ (fun e => e.elim0) (fun e => ?_) hκ
    (fun _ => boundary_scale_half hd hd1) hδ hδ1 out hc0 (aux a B v hf hk hD emb hq hatt s R e2 e3 e4 e5) fl hflow hV (by rw [lt_div_iff₀ hc0] at s2; linarith) x hx
  · change τ ≤ 5 / 2 * Real.sqrt τ; linarith
  · change 1 * τ ≤ τ * 1; linarith


end Steklov.Realization.Nonlinear
