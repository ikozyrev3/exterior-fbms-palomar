module

public import SteklovLean.Realization.Analytic.ContinuousTransport

@[expose] public section

/-! **`HasContinuousTransport` for the normed spaces.** The continuous linear maps of `HasContinuousTransport` refer to the product topology of the broken spaces; here the same statement for the topology of the norm, for abstract normed spaces. -/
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
local instance localInstance_9a8e1100_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩


/-- A family `𝒜 p` of maps of normed spaces and isomorphisms onto fixed spaces with the properties `qX`, `qY`, all norms at most `M`, for which the transported map is continuous in `p`. -/
def NormTransport {P : Type*} [TopologicalSpace P] {A B : P → Type} [∀ p, NormedAddCommGroup (A p)] [∀ p, NormedSpace ℝ (A p)] [∀ p, NormedAddCommGroup (B p)] [∀ p, NormedSpace ℝ (B p)] {A₀ B₀ : Type} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
    (qX : ∀ p, (A p → A₀) → Prop) (qY : ∀ p, (B p → B₀) → Prop) (𝒜 : ∀ p, A p →L[ℝ] B p) (M : ℝ) : Prop :=
  ∃ (eX : ∀ p, A p ≃L[ℝ] A₀) (eY : ∀ p, B p ≃L[ℝ] B₀), ((∀ p, qX p (eX p)) ∧ ∀ p, qY p (eY p)) ∧
    ((∀ p x, ‖eX p x‖ ≤ M * ‖x‖) ∧ (∀ p x, ‖(eX p).symm x‖ ≤ M * ‖x‖) ∧ (∀ p y, ‖eY p y‖ ≤ M * ‖y‖) ∧ ∀ p y, ‖(eY p).symm y‖ ≤ M * ‖y‖) ∧
    Continuous fun p => ((eY p : B p →L[ℝ] B₀).comp (𝒜 p)).comp ((eX p).symm : A₀ →L[ℝ] A p)

/-- The maps of a family that satisfies `q`, transported. -/
def NormTransports {P : Type*} [TopologicalSpace P] {A B : P → Type} [∀ p, NormedAddCommGroup (A p)] [∀ p, NormedSpace ℝ (A p)] [∀ p, NormedAddCommGroup (B p)] [∀ p, NormedSpace ℝ (B p)] {A₀ B₀ : Type} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
    (q : ∀ p, A p → B p → Prop) (qX : ∀ p, (A p → A₀) → Prop) (qY : ∀ p, (B p → B₀) → Prop) (M : ℝ) : Prop :=
  ∀ 𝒜 : ∀ p, A p →L[ℝ] B p, (∀ p x, q p x (𝒜 p x)) → NormTransport qX qY 𝒜 M

variable {P : Type*} [TopologicalSpace P] {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {γ β : I → ℕ} {d : ℝ} {B : SheetBase d} {m₀ : ∀ i, SheetMarks (γ i) (β i) d} {m : P → ∀ i, SheetMarks (γ i) (β i) d} {c0 : ℝ}
  {SF₀ : EF → ℝ} {SF : P → EF → ℝ} {SH₀ : EH → ℝ} {SH : P → EH → ℝ}
  {hF₀ : ∀ e, neckDNThreshold ≤ SF₀ e} {hH₀ : ∀ e, neckDNThreshold ≤ SH₀ e} {hF : ∀ F e, neckDNThreshold ≤ SF F e} {hH : ∀ F e, neckDNThreshold ≤ SH F e}
  {𝔯₀ : ∀ _ : I, FilledCylinder (filledDoublingA d) → ℝ} {𝔯 : P → ∀ _ : I, FilledCylinder (filledDoublingA d) → ℝ}
  {h𝔯₀ : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (m₀ i).tF) (mixAngle (m₀ i).θF (m₀ i).θH) (sheetHole B.R (m₀ i).tF), 0 ≤ 𝔯₀ i p}
  {h𝔯 : ∀ F i, ∀ p ∈ sheetClosedDomain (sheetTau (m F i).tF) (mixAngle (m F i).θF (m F i).θH) (sheetHole B.R (m F i).tF), 0 ≤ 𝔯 F i p}
  {Φ : P → I → ℝ × ℝ → ℝ × ℝ}

theorem normTransports_of_continuous {M : ℝ} (q : ∀ F, BrokenHeights (hF F) (hH F) (fun i => (B.sheet (m F i)).T) B.pos B.α B.δ → BrokenData (fun i => (B.sheet (m F i)).T) B.pos B.α B.δ c0 (𝔯 F) (h𝔯 F) (SF F) (SH F) → Prop)
    (h : ∀ 𝒜 : ∀ F, BrokenHeights (hF F) (hH F) (fun i => (B.sheet (m F i)).T) B.pos B.α B.δ →L[ℝ] BrokenData (fun i => (B.sheet (m F i)).T) B.pos B.α B.δ c0 (𝔯 F) (h𝔯 F) (SF F) (SH F), (∀ F x, q F x (𝒜 F x)) → HasContinuousTransport hF₀ hH₀ h𝔯₀ Φ 𝒜 M) :
    NormTransports (A := fun F => BrokenHeights (hF F) (hH F) (fun i => (B.sheet (m F i)).T) B.pos B.α B.δ) (B := fun F => BrokenData (fun i => (B.sheet (m F i)).T) B.pos B.α B.δ c0 (𝔯 F) (h𝔯 F) (SF F) (SH F))
      (A₀ := BrokenHeights hF₀ hH₀ (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ) (B₀ := BrokenData (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ c0 𝔯₀ h𝔯₀ SF₀ SH₀) q (fun F => IsHeightTransport (Φ F)) (fun F => IsDataTransport (Φ F)) M :=
  fun 𝒜 h𝒜 => h 𝒜 h𝒜


end Steklov.Realization.Analytic
