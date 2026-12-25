module

public import SteklovLean.Realization.Analytic.BrokenFamily

@[expose] public section

/-! **Operators of a family of surfaces, transported to fixed spaces, continuous in the parameter.** -/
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
local instance localInstance_125c3787_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩


variable {P : Type*} [TopologicalSpace P] {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {γ β : I → ℕ} {d : ℝ} {B : SheetBase d} {m₀ : ∀ i, SheetMarks (γ i) (β i) d} {m : P → ∀ i, SheetMarks (γ i) (β i) d} {c0 : ℝ}
  {SF₀ : EF → ℝ} {SF : P → EF → ℝ} {SH₀ : EH → ℝ} {SH : P → EH → ℝ}
  {hF₀ : ∀ e, neckDNThreshold ≤ SF₀ e} {hH₀ : ∀ e, neckDNThreshold ≤ SH₀ e} {hF : ∀ F e, neckDNThreshold ≤ SF F e} {hH : ∀ F e, neckDNThreshold ≤ SH F e}
  {𝔯₀ : ∀ _ : I, FilledCylinder (filledDoublingA d) → ℝ} {𝔯 : P → ∀ _ : I, FilledCylinder (filledDoublingA d) → ℝ}
  {h𝔯₀ : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (m₀ i).tF) (mixAngle (m₀ i).θF (m₀ i).θH) (sheetHole B.R (m₀ i).tF), 0 ≤ 𝔯₀ i p}
  {h𝔯 : ∀ F i, ∀ p ∈ sheetClosedDomain (sheetTau (m F i).tF) (mixAngle (m F i).θF (m F i).θH) (sheetHole B.R (m F i).tF), 0 ≤ 𝔯 F i p}
  {kF : P → EF → ℝ → ℝ} {kH : P → EH → ℝ → ℝ} (LF : ∀ F e, NeckLink (SF₀ e) (SF F e) (neckStretch (SF₀ e) (SF F e)) (kF F e)) (LH : ∀ F e, NeckLink (SH₀ e) (SH F e) (neckStretch (SH₀ e) (SH F e)) (kH F e))
  (hα1 : (B.α : ℝ) ≤ 1) {Φ : P → I → ℝ × ℝ → ℝ × ℝ}

/-- **Transport that is continuous in the parameter.** There are isomorphisms `eX F`, `eY F` of the broken spaces of the surface `F` onto fixed broken spaces. They are the changes of variables `neckStretch` on the necks and `Φ F` on the sheets and the identity on the amplitudes, gauges and jumps
(`IsHeightTransport`, `IsDataTransport`; these descriptions determine them, see `IsHeightTransport.unique`). All norms are at most `M`, and `eY F ∘ 𝒜 F ∘ (eX F)⁻¹` is continuous in `F` in the
operator norm. The description is essential: without it `eY F := 𝒜 F₀ ∘ eX F ∘ (𝒜 F)⁻¹` would make the statement true for any `𝒜`. -/
def HasContinuousTransport (hF₀ : ∀ e, neckDNThreshold ≤ SF₀ e) (hH₀ : ∀ e, neckDNThreshold ≤ SH₀ e) (h𝔯₀ : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (m₀ i).tF) (mixAngle (m₀ i).θF (m₀ i).θH) (sheetHole B.R (m₀ i).tF), 0 ≤ 𝔯₀ i p) (Φ : P → I → ℝ × ℝ → ℝ × ℝ)
    (𝒜 : ∀ F, BrokenHeights (hF F) (hH F) (fun i => (B.sheet (m F i)).T) B.pos B.α B.δ →L[ℝ] BrokenData (fun i => (B.sheet (m F i)).T) B.pos B.α B.δ c0 (𝔯 F) (h𝔯 F) (SF F) (SH F)) (M : ℝ) : Prop :=
  ∃ (eX : ∀ F, BrokenHeights (hF F) (hH F) (fun i => (B.sheet (m F i)).T) B.pos B.α B.δ ≃L[ℝ] BrokenHeights hF₀ hH₀ (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ) (eY : ∀ F, BrokenData (fun i => (B.sheet (m F i)).T) B.pos B.α B.δ c0 (𝔯 F) (h𝔯 F) (SF F) (SH F) ≃L[ℝ] BrokenData (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ c0 𝔯₀ h𝔯₀ SF₀ SH₀),
      ((∀ F, IsHeightTransport (Φ F) (eX F)) ∧ ∀ F, IsDataTransport (Φ F) (eY F)) ∧
      ((∀ F x, ‖eX F x‖ ≤ M * ‖x‖) ∧ (∀ F x, ‖(eX F).symm x‖ ≤ M * ‖x‖) ∧ (∀ F y, ‖eY F y‖ ≤ M * ‖y‖) ∧ ∀ F y, ‖(eY F).symm y‖ ≤ M * ‖y‖) ∧
      Continuous fun F => ((eY F : _ →L[ℝ] BrokenData (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ c0 𝔯₀ h𝔯₀ SF₀ SH₀).comp (𝒜 F)).comp ((eX F).symm : BrokenHeights hF₀ hH₀ (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ →L[ℝ] _)

/-- **The pieces give the transport.** -/
theorem hasContinuousTransport_of_pieces (h2F : ∀ e, 2 < SF₀ e) (h2H : ∀ e, 2 < SH₀ e) (χ : ForceProfileCutoff) {eF : EF × Bool ≃ Σ i, Fin (γ i)} {eH : EH × Bool ≃ Σ i, Fin (β i)} (o : P)
    {C K : P → I → ℝ} (links : ∀ F i, SheetLink B (C F i) (K F i) (m₀ i) (m F i) (Φ F i)) (far : ∀ i j, filledDoublingA d + 1 ≤ ((m₀ i).tF j).val)
    (D : ∀ F, PieceDifferences (hF F) (hH F) (fun i => (B.sheet (m F i)).T) B.pos B.α B.δ c0 (𝔯 F) (h𝔯 F))
    (𝒜 : ∀ F, BrokenHeights (hF F) (hH F) (fun i => (B.sheet (m F i)).T) B.pos B.α B.δ →L[ℝ] BrokenData (fun i => (B.sheet (m F i)).T) B.pos B.α B.δ c0 (𝔯 F) (h𝔯 F) (SF F) (SH F))
    (h𝒜 : ∀ F x, (D F).IsGluedImage eF eH χ hα1 x (𝒜 F x))
    (cF : ∀ e, Continuous fun F => neckConj (LF F e) hα1 (neckDN_pos (hF₀ e)) (neckDN_pos (hF F e)) (neckClosedC2JacobiCLM (neckDN_pos (hF F e)).le hα1 + (D F).neckF e))
    (cH : ∀ e, Continuous fun F => halfConj (LH F e) hα1 (neckDN_pos (hH₀ e)) (neckDN_pos (hH F e)) (articleBrokenHalfNeckJacobiCLM (SH F e) (neckDN_pos (hH F e)) B.α hα1 + (D F).neckH e))
    (dF : ∀ e r, Continuous fun F => fullEndConj (LF F e) hα1 (neckDN_pos (hF₀ e)) (neckDN_pos (hF F e)) (neckC2RadialTraceCLM (neckDN_pos (hF F e)).le B.α (cylinderEndpoint (neckDN_pos (hF F e)) r) + (D F).endF e r))
    (dH : ∀ e r, Continuous fun F => halfEndConj (LH F e) hα1 (neckDN_pos (hH₀ e)) (neckDN_pos (hH F e)) (neckHalfC1RadialTraceCLM (neckDN_pos (hH F e)).le B.α (cylinderEndpoint (neckDN_pos (hH F e)) r) + (D F).endH e r))
    {M : ℝ} (hM : 20 * 512 ^ 3 ≤ M) (eU : ∀ F i, (B.sheet (m F i)).Space ≃L[ℝ] (B.sheet (m₀ i)).Space) (eQ : ∀ F i, (B.source (m F i) c0 (𝔯 F i) (h𝔯 F i)).Space ≃L[ℝ] (B.source (m₀ i) c0 (𝔯₀ i) (h𝔯₀ i)).Space)
    (hU : ∀ F i u, ∀ p ∈ (B.sheet (m₀ i)).closed, (B.sheet (m₀ i)).toFun (eU F i u) p = (B.sheet (m F i)).toFun u (Φ F i p))
    (hQ : ∀ F i q, ∀ p ∈ sheetClosedDomain (sheetTau (m₀ i).tF) (mixAngle (m₀ i).θF (m₀ i).θH) (sheetHole B.R (m₀ i).tF), (B.source (m₀ i) c0 (𝔯₀ i) (h𝔯₀ i)).toFun (eQ F i q) p = (B.source (m F i) c0 (𝔯 F i) (h𝔯 F i)).toFun q (cylinderMap (filledDoublingA d) (Φ F i) p))
    (n1 : ∀ F i, ‖(eU F i : (B.sheet (m F i)).Space →L[ℝ] (B.sheet (m₀ i)).Space)‖ ≤ M) (n2 : ∀ F i, ‖((eU F i).symm : (B.sheet (m₀ i)).Space →L[ℝ] (B.sheet (m F i)).Space)‖ ≤ M)
    (n3 : ∀ F i, ‖(eQ F i : (B.source (m F i) c0 (𝔯 F i) (h𝔯 F i)).Space →L[ℝ] (B.source (m₀ i) c0 (𝔯₀ i) (h𝔯₀ i)).Space)‖ ≤ M)
    (n4 : ∀ F i, ‖((eQ F i).symm : (B.source (m₀ i) c0 (𝔯₀ i) (h𝔯₀ i)).Space →L[ℝ] (B.source (m F i) c0 (𝔯 F i) (h𝔯 F i)).Space)‖ ≤ M)
    (Nm : ∀ F i, (B.sheet (m F i)).Space →L[ℝ] (B.source (m F i) c0 (𝔯 F i) (h𝔯 F i)).Space) (hN : ∀ F (x : BrokenHeights (hF F) (hH F) (fun i => (B.sheet (m F i)).T) B.pos B.α B.δ) i, (𝒜 F x).2.1 i = Nm F i (x.2 i))
    (cS : ∀ i, Continuous fun F => (eQ F i : (B.source (m F i) c0 (𝔯 F i) (h𝔯 F i)).Space →L[ℝ] (B.source (m₀ i) c0 (𝔯₀ i) (h𝔯₀ i)).Space).comp ((Nm F i).comp ((eU F i).symm : (B.sheet (m₀ i)).Space →L[ℝ] (B.sheet (m F i)).Space)))
    (cHF : ∀ i (j : Fin (γ i)), Continuous fun F => ((D F).holeF i j).comp ((eU F i).symm : (B.sheet (m₀ i)).Space →L[ℝ] (B.sheet (m F i)).Space))
    (cHH : ∀ i (j : Fin (β i)), Continuous fun F => ((D F).holeH i j).comp ((eU F i).symm : (B.sheet (m₀ i)).Space →L[ℝ] (B.sheet (m F i)).Space)) :
    HasContinuousTransport hF₀ hH₀ h𝔯₀ Φ 𝒜 M :=
  exists_isomorphisms_continuous LF LH hα1 h2F h2H χ o links far D 𝒜 h𝒜 cF cH dF dH hM eU eQ hU hQ n1 n2 n3 n4 Nm hN cS cHF cHH


end Steklov.Realization.Analytic
